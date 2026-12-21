/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "bv_refinement.h"

#include <util/arith_tools.h>
#include <util/ieee_float.h>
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
        report_congruence();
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
        report_congruence();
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

  for(approximationt &approximation : this->approximations)
    check_SAT(approximation);
}

void bv_refinementt::report_congruence()
{
  if(!config_.refine_congruence)
    return;

  log.statistics() << "Congruence: sharing hits " << congruence_sharing_hits
                   << ", lazy lemmas " << congruence_lemmas
                   << ", crosswise commutative lemmas "
                   << congruence_comm_lemmas << messaget::eom;
}

/// Lazy Ackermann expansion: for every pair of approximations of the same
/// operator whose operand values coincide in the current model but whose
/// results differ, add (operands equal) => (results equal). The constraint
/// holds in every model of the exact formula because the operator is a
/// function of its operands (including the rounding mode for floating-point
/// operations). Two cases need care, because the exact circuit then has
/// unconstrained bits and is not a function of its operands:
/// - floating-point operations with a rounding mode outside 0, ..., 4: no
///   lemma if the model has such a rounding mode, and the rounding mode is
///   constrained to the model's valid one in the premise otherwise;
/// - integer / and % with divisor zero: the premise requires a non-zero
///   divisor, and there is no lemma if the model has a zero divisor.
///
/// For the commutative operations (integer multiplication, floating-point
/// addition and multiplication with a constant rounding mode) the pairs are
/// matched on the sorted operand values. Besides the lemma for the same
/// operand order
///   (a.op0 == b.op0 && a.op1 == b.op1 [&& a.op2 == b.op2]) => a.res == b.res
/// this adds, when the model has the operand values swapped, the crosswise
/// lemma
///   (a.op0 == b.op1 && a.op1 == b.op0 [&& a.op2 == b.op2]) => a.res == b.res
/// Each pair is constrained at most once per kind of lemma.
/// \return true if a constraint was added
bv_refinementt::congruence_pair_keyt bv_refinementt::congruence_pair_key(
  const approximationt &a,
  const approximationt &b)
{
  const auto ids = std::minmax(a.id_nr, b.id_nr);
  const bool symbolic_rm =
    !a.rm_bv.empty() && !bv_utilst::is_constant(a.rm_bv);
  return {ids.first, ids.second, symbolic_rm ? a.rm_value : mp_integer(-1)};
}

bool bv_refinementt::add_congruence_lemmas()
{
  using value_keyt = std::
    tuple<irep_idt, typet, bool, mp_integer, mp_integer, mp_integer>;
  std::map<value_keyt, approximationt *> representative;
  bool added = false;

  for(approximationt &a : approximations)
  {
    const irep_idt &id = a.expr.id();
    const bool is_float_op = a.no_operands == 3;
    const bool is_division = id == ID_div || id == ID_mod;

    if(
      is_float_op &&
      (a.op2_value < 0 || a.op2_value > ieee_floatt::ROUND_TO_AWAY))
    {
      continue;
    }

    if(is_division && a.op1_value == 0)
      continue;

    const bool commutative =
      (id == ID_mult && a.no_operands == 2) ||
      ((id == ID_floatbv_plus || id == ID_floatbv_mult) && is_float_op &&
       bv_utilst::is_constant(a.op2_bv));

    const bool swap = commutative && a.op1_value < a.op0_value;
    value_keyt key{
      id,
      a.expr.type(),
      commutative,
      swap ? a.op1_value : a.op0_value,
      a.no_operands >= 2 ? (swap ? a.op0_value : a.op1_value) : mp_integer(0),
      is_float_op ? a.op2_value : mp_integer(0)};

    const auto ins = representative.emplace(std::move(key), &a);
    if(ins.second)
      continue;

    approximationt &b = *ins.first->second;
    if(a.result_value == b.result_value)
      continue;

    const bool same_order =
      a.op0_value == b.op0_value &&
      (a.no_operands < 2 || a.op1_value == b.op1_value);

    bvt premise;
    if(same_order)
    {
      if(!congruence_pairs.insert(congruence_pair_key(a, b)).second)
        continue;

      premise.push_back(bv_utils.equal(a.op0_bv, b.op0_bv));
      if(a.no_operands >= 2)
        premise.push_back(bv_utils.equal(a.op1_bv, b.op1_bv));
    }
    else
    {
      // the same key, but not the same operand order: both operations are
      // commutative and their operand values are swapped
      INVARIANT(
        commutative && a.no_operands >= 2 && a.op0_value == b.op1_value &&
          a.op1_value == b.op0_value,
        "crosswise lemma requires swapped operand values");

      if(!congruence_comm_pairs.insert(congruence_pair_key(a, b)).second)
        continue;

      premise.push_back(bv_utils.equal(a.op0_bv, b.op1_bv));
      premise.push_back(bv_utils.equal(a.op1_bv, b.op0_bv));
    }

    if(is_float_op)
    {
      premise.push_back(bv_utils.equal(a.op2_bv, b.op2_bv));
      if(!bv_utilst::is_constant(a.op2_bv))
      {
        premise.push_back(bv_utils.equal(
          a.op2_bv, bv_utils.build_constant(a.op2_value, a.op2_bv.size())));
      }
    }

    if(is_division)
      premise.push_back(!bv_utils.is_zero(a.op1_bv));

    prop.l_set_to_true(prop.limplies(
      prop.land(premise), bv_utils.equal(a.result_bv, b.result_bv)));

    if(same_order)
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
