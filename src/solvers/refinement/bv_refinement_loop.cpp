/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "bv_refinement.h"

#include <util/xml.h>

#include <algorithm>
#include <tuple>

bv_refinementt::bv_refinementt(const infot &info)
  : bv_pointerst(*info.ns, *info.prop, *info.message_handler),
    progress(false),
    config_(info)
{
  // check features we need
  PRECONDITION(prop.has_assumptions());
  PRECONDITION(prop.has_set_to());
  PRECONDITION(prop.has_is_in_conflict());
}

decision_proceduret::resultt bv_refinementt::dec_solve(const exprt &assumption)
{
  // do the usual post-processing
  log.progress() << "BV-Refinement: post-processing" << messaget::eom;
  finish_eager_conversion();
  if(config_.refine_one_shot_simplifier)
    prop.set_one_shot_simplifier();

  log.debug() << "Solving with " << prop.solver_text() << messaget::eom;

  unsigned iteration=0;

  // now enter the loop
  while(true)
  {
    iteration++;

    log.progress() << "BV-Refinement: iteration " << iteration << messaget::eom;

    // output the very same information in a structured fashion
    if(config_.output_xml)
    {
      xmlt xml("refinement-iteration");
      xml.data=std::to_string(iteration);
      log.status() << xml << '\n';
    }

    switch(prop_solve())
    {
    case resultt::D_SATISFIABLE:
      check_SAT();
      if(!progress)
      {
        log.status() << "BV-Refinement: got SAT, and it simulates => SAT"
                     << messaget::eom;
        log.statistics() << "Total iterations: " << iteration << messaget::eom;
        if(config_.refine_congruence)
        {
          log.statistics() << "Congruence: sharing hits "
                           << congruence_sharing_hits << ", lazy lemmas "
                           << congruence_lemmas << messaget::eom;
          if(config_.refine_congruence_comm)
            log.statistics() << "Congruence: crosswise commutative lemmas "
                             << congruence_comm_lemmas << messaget::eom;
        }
        return resultt::D_SATISFIABLE;
      }
      else
        log.progress() << "BV-Refinement: got SAT, and it is spurious, refining"
                       << messaget::eom;
      break;

    case resultt::D_UNSATISFIABLE:
      check_UNSAT();
      if(!progress)
      {
        log.status()
          << "BV-Refinement: got UNSAT, and the proof passes => UNSAT"
          << messaget::eom;
        log.statistics() << "Total iterations: " << iteration << messaget::eom;
        if(config_.refine_congruence)
        {
          log.statistics() << "Congruence: sharing hits "
                           << congruence_sharing_hits << ", lazy lemmas "
                           << congruence_lemmas << messaget::eom;
          if(config_.refine_congruence_comm)
            log.statistics() << "Congruence: crosswise commutative lemmas "
                             << congruence_comm_lemmas << messaget::eom;
        }
        return resultt::D_UNSATISFIABLE;
      }
      else
        log.progress()
          << "BV-Refinement: got UNSAT, and the proof fails, refining"
          << messaget::eom;
      break;

    case resultt::D_ERROR:
      return resultt::D_ERROR;
    }
  }
}

decision_proceduret::resultt bv_refinementt::prop_solve()
{
  // this puts the underapproximations into effect
  std::vector<exprt> assumptions;

  for(const approximationt &approximation : approximations)
  {
    assumptions.insert(
      assumptions.end(),
      approximation.over_assumptions.begin(),
      approximation.over_assumptions.end());
    assumptions.insert(
      assumptions.end(),
      approximation.under_assumptions.begin(),
      approximation.under_assumptions.end());
  }

  push(assumptions);
  propt::resultt result = prop.prop_solve(assumption_stack);
  pop();

  // clang-format off
  switch(result)
  {
  case propt::resultt::P_SATISFIABLE: return resultt::D_SATISFIABLE;
  case propt::resultt::P_UNSATISFIABLE: return resultt::D_UNSATISFIABLE;
  case propt::resultt::P_ERROR: return resultt::D_ERROR;
  }
  // clang-format off

  UNREACHABLE;
}

void bv_refinementt::check_SAT()
{
  progress=false;

  arrays_overapproximated();

  // get values before modifying the formula
  for(approximationt &approximation : this->approximations)
    get_values(approximation);

  if(config_.refine_congruence && add_congruence_lemmas())
    progress = true;

  if(config_.refine_topo_taint)
  {
    check_SAT_topo_taint();
    return;
  }

  for(approximationt &approximation : this->approximations)
    check_SAT(approximation);
}

/// --refine-topo-taint: check the approximations in creation order, but skip
/// those with an operand that is the result of an approximation refined
/// earlier in this iteration: the model value of that operand is about to
/// change. Skipped approximations are checked again in the next iteration.
/// If nothing is refined, nothing is skipped, so the iteration checks every
/// approximation, as without the option.
void bv_refinementt::check_SAT_topo_taint()
{
  // approximations are only ever appended, in increasing id order
  if(topo_dependencies_computed != approximations.size())
  {
    std::map<std::vector<unsigned>, std::size_t> result_owner;
    for(const approximationt &a : approximations)
    {
      std::vector<unsigned> lits;
      for(const literalt &l : a.result_bv)
        lits.push_back(l.get());
      result_owner.emplace(std::move(lits), a.id_nr);
    }

    topo_dependencies.assign(approximations.size(), {});
    for(const approximationt &a : approximations)
    {
      const bvt *const operands[] = {&a.op0_bv, &a.op1_bv, &a.op2_bv};
      for(std::size_t i = 0; i < a.no_operands && i < 3; ++i)
      {
        std::vector<unsigned> lits;
        for(const literalt &l : *operands[i])
          lits.push_back(l.get());
        const auto owner = result_owner.find(lits);
        if(owner != result_owner.end() && owner->second != a.id_nr)
          topo_dependencies[a.id_nr].push_back(owner->second);
      }
    }
    topo_dependencies_computed = approximations.size();
  }

  const bool progress_before = progress;
  std::vector<bool> refined(approximations.size(), false);
  bool refined_any = false;

  for(approximationt &a : approximations)
  {
    const auto &dependencies = topo_dependencies[a.id_nr];
    if(std::any_of(
         dependencies.begin(), dependencies.end(), [&refined](std::size_t d) {
           return refined[d];
         }))
    {
      continue;
    }

    progress = false;
    check_SAT(a);
    if(progress)
    {
      refined[a.id_nr] = true;
      refined_any = true;
    }
  }

  progress = progress_before || refined_any;
}

/// Lazy Ackermann expansion: for every pair of approximations of the same
/// operator whose operand values coincide in the current model but whose
/// results differ, add (operands equal) => (results equal). The constraint
/// holds in every model of the exact formula because the operator is a
/// function of its operands (including the rounding mode for floating-point
/// operations). Each pair is constrained at most once.
/// \return true if a constraint was added
bool bv_refinementt::add_congruence_lemmas()
{
  if(config_.refine_congruence_comm)
    return add_congruence_lemmas_comm();

  using value_keyt =
    std::tuple<irep_idt, typet, mp_integer, mp_integer, mp_integer>;
  std::map<value_keyt, approximationt *> representative;
  bool added = false;

  for(approximationt &a : approximations)
  {
    value_keyt key{
      a.expr.id(),
      a.expr.type(),
      a.op0_value,
      a.no_operands >= 2 ? a.op1_value : mp_integer(0),
      a.no_operands >= 3 ? a.op2_value : mp_integer(0)};

    const auto ins = representative.emplace(std::move(key), &a);
    if(ins.second)
      continue;

    approximationt &b = *ins.first->second;
    if(a.result_value == b.result_value)
      continue;

    if(!congruence_pairs.insert(std::minmax(a.id_nr, b.id_nr)).second)
      continue;

    bvt operands_equal;
    operands_equal.push_back(bv_utils.equal(a.op0_bv, b.op0_bv));
    if(a.no_operands >= 2)
      operands_equal.push_back(bv_utils.equal(a.op1_bv, b.op1_bv));
    if(a.no_operands >= 3)
      operands_equal.push_back(bv_utils.equal(a.op2_bv, b.op2_bv));

    prop.l_set_to_true(prop.limplies(
      prop.land(operands_equal), bv_utils.equal(a.result_bv, b.result_bv)));
    ++congruence_lemmas;
    added = true;
  }

  return added;
}

/// Variant of add_congruence_lemmas (--refine-congruence-comm) that also
/// matches commutative operations with swapped operand values: integer
/// multiplication and floating-point addition and multiplication with a
/// constant rounding mode. Their key sorts the two operand values; the
/// rounding mode stays in its slot. Besides the direct lemma
/// (a.op0 == b.op0 && a.op1 == b.op1 [&& a.op2 == b.op2]) => a.res == b.res,
/// this adds the crosswise lemma
/// (a.op0 == b.op1 && a.op1 == b.op0 [&& a.op2 == b.op2]) => a.res == b.res
/// when the model has the operand values swapped.
/// \return true if a constraint was added
bool bv_refinementt::add_congruence_lemmas_comm()
{
  using value_keyt =
    std::tuple<irep_idt, typet, mp_integer, mp_integer, mp_integer>;
  std::map<value_keyt, approximationt *> representative;
  bool added = false;

  for(approximationt &a : approximations)
  {
    const bool commutative =
      (a.expr.id() == ID_mult && a.no_operands == 2) ||
      ((a.expr.id() == ID_floatbv_plus || a.expr.id() == ID_floatbv_mult) &&
       a.no_operands == 3 && bv_utilst::is_constant(a.op2_bv) &&
       a.op2_value >= 0 && a.op2_value < 5);

    const bool swap = commutative && a.op1_value < a.op0_value;
    value_keyt key{
      a.expr.id(),
      a.expr.type(),
      swap ? a.op1_value : a.op0_value,
      a.no_operands >= 2 ? (swap ? a.op0_value : a.op1_value) : mp_integer(0),
      a.no_operands >= 3 ? a.op2_value : mp_integer(0)};

    const auto ins = representative.emplace(std::move(key), &a);
    if(ins.second)
      continue;

    approximationt &b = *ins.first->second;
    if(a.result_value == b.result_value)
      continue;

    const bool direct =
      a.op0_value == b.op0_value &&
      (a.no_operands < 2 || a.op1_value == b.op1_value);

    bvt operands_equal;
    if(direct)
    {
      if(!congruence_pairs.insert(std::minmax(a.id_nr, b.id_nr)).second)
        continue;

      operands_equal.push_back(bv_utils.equal(a.op0_bv, b.op0_bv));
      if(a.no_operands >= 2)
        operands_equal.push_back(bv_utils.equal(a.op1_bv, b.op1_bv));
      if(a.no_operands >= 3)
        operands_equal.push_back(bv_utils.equal(a.op2_bv, b.op2_bv));
    }
    else
    {
      // same key, not the direct case: only possible for commutative
      // operations, whose operand values are swapped
      INVARIANT(
        commutative && a.no_operands >= 2 && a.op0_value == b.op1_value &&
          a.op1_value == b.op0_value,
        "crosswise match requires swapped operand values");

      if(!congruence_comm_pairs.insert(std::minmax(a.id_nr, b.id_nr)).second)
        continue;

      operands_equal.push_back(bv_utils.equal(a.op0_bv, b.op1_bv));
      operands_equal.push_back(bv_utils.equal(a.op1_bv, b.op0_bv));
      if(a.no_operands >= 3)
        operands_equal.push_back(bv_utils.equal(a.op2_bv, b.op2_bv));
    }

    prop.l_set_to_true(prop.limplies(
      prop.land(operands_equal), bv_utils.equal(a.result_bv, b.result_bv)));
    if(direct)
      ++congruence_lemmas;
    else
      ++congruence_comm_lemmas;
    added = true;
  }

  return added;
}

void bv_refinementt::check_UNSAT()
{
  progress=false;

  for(approximationt &approximation : this->approximations)
    check_UNSAT(approximation);
}
