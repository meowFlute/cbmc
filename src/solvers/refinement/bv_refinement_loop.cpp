/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "bv_refinement.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/bv_arithmetic.h>
#include <util/ieee_float.h>
#include <util/mathematical_expr.h>
#include <util/ssa_expr.h>
#include <util/std_expr.h>
#include <util/xml.h>

#include <algorithm>
#include <map>
#include <tuple>
#include <utility>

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
  // do the usual post-processing; --refine-dyadic runs it once, and honours
  // the assumption, which the other refinement modes ignore
  if(!config_.refine_dyadic || !post_processing_done)
  {
    log.progress() << "BV-Refinement: post-processing" << messaget::eom;
    finish_eager_conversion();
    if(config_.refine_dyadic)
      prop.set_one_shot_simplifier();
    post_processing_done = true;
  }

  log.debug() << "Solving with " << prop.solver_text() << messaget::eom;

  const bool has_assumption = config_.refine_dyadic && assumption.is_not_nil();
  if(has_assumption)
    push({assumption});

  unsigned iteration = 0;

  // now enter the loop
  while(true)
  {
    iteration++;

    log.progress() << "BV-Refinement: iteration " << iteration << messaget::eom;

    // output the very same information in a structured fashion
    if(config_.output_xml)
    {
      xmlt xml("refinement-iteration");
      xml.data = std::to_string(iteration);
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
        if(config_.refine_dyadic)
          log_dyadic_statistics();
        if(has_assumption)
          pop();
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
        if(config_.refine_dyadic)
          log_dyadic_statistics();
        if(has_assumption)
          pop();
        return resultt::D_UNSATISFIABLE;
      }
      else
        log.progress()
          << "BV-Refinement: got UNSAT, and the proof fails, refining"
          << messaget::eom;
      break;

    case resultt::D_ERROR:
      if(has_assumption)
        pop();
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

void bv_refinementt::rebuild_topo_order()
{
  const std::size_t n = approx_by_id.size();
  topo_order.clear();
  topo_order.reserve(n);

  std::vector<std::size_t> indegree(n, 0);
  std::vector<std::vector<std::size_t>> dependents(n);

  for(std::size_t id = 0; id < n; ++id)
  {
    const approximationt *a = approx_by_id[id];
    indegree[id] = a->upstream_deps.size();
    for(const std::size_t u : a->upstream_deps)
    {
      if(u < n)
        dependents[u].push_back(id);
    }
  }

  std::vector<std::size_t> queue;
  queue.reserve(n);
  for(std::size_t id = 0; id < n; ++id)
  {
    if(indegree[id] == 0)
      queue.push_back(id);
  }

  std::vector<bool> visited(n, false);
  for(std::size_t head = 0; head < queue.size(); ++head)
  {
    const std::size_t u = queue[head];
    visited[u] = true;
    topo_order.push_back(approx_by_id[u]);
    for(const std::size_t v : dependents[u])
    {
      if(indegree[v] > 0 && --indegree[v] == 0)
        queue.push_back(v);
    }
  }

  if(topo_order.size() < n)
  {
    for(std::size_t id = 0; id < n; ++id)
    {
      if(!visited[id])
        topo_order.push_back(approx_by_id[id]);
    }
  }
}

bool bv_refinementt::is_witness_covered(const approximationt &a) const
{
  if(a.over_state == MAX_STATE)
    return true;
  if(a.emitted_boxes.empty())
    return false;

  if(a.expr.type().id() == ID_floatbv)
  {
    const ieee_float_spect spec(to_floatbv_type(a.expr.type()));
    std::array<ieee_float_valuet, 3> vals = {
      ieee_float_valuet(spec),
      ieee_float_valuet(spec),
      ieee_float_valuet(spec)};
    const mp_integer raw_vals[3] = {a.op0_value, a.op1_value, a.op2_value};
    for(std::size_t idx = 0; idx < a.no_operands; ++idx)
      vals[idx].unpack(raw_vals[idx]);

    for(const auto &box : a.emitted_boxes)
    {
      if(!box.is_float || box.n != a.no_operands)
        continue;
      if(box.has_rm && box.rm != a.rm_value)
        continue;
      bool all_match = true;
      for(std::size_t idx = 0; idx < a.no_operands; ++idx)
      {
        if(!float_cell_contains(box.float_cells[idx], vals[idx]))
        {
          all_match = false;
          break;
        }
      }
      if(all_match)
        return true;
    }
    return false;
  }

  if(
    a.expr.type().id() == ID_signedbv || a.expr.type().id() == ID_unsignedbv)
  {
    const bv_spect spec(a.expr.type());
    const mp_integer v0 =
      unpack_int_value(a.op0_value, spec.width, spec.is_signed);
    const mp_integer v1 =
      unpack_int_value(a.op1_value, spec.width, spec.is_signed);

    for(const auto &box : a.emitted_boxes)
    {
      if(box.is_float || box.n != 2)
        continue;
      if(
        v0 >= box.int_cells[0].lo && v0 <= box.int_cells[0].hi &&
        v1 >= box.int_cells[1].lo && v1 <= box.int_cells[1].hi)
      {
        return true;
      }
    }
    return false;
  }

  return false;
}

void bv_refinementt::check_SAT()
{
  progress = false;

  arrays_overapproximated();

  // get values before modifying the formula
  for(approximationt &approximation : this->approximations)
    get_values(approximation);

  if(!config_.refine_dyadic)
  {
    if(config_.refine_congruence && add_congruence_lemmas())
      progress = true;

    if(config_.refine_topo_taint)
    {
      check_SAT_topo_taint();
      return;
    }

    for(approximationt &approximation : this->approximations)
      check_SAT(approximation);
    return;
  }

  // Witness-driven functional consistency: on equivalence (miter) problems
  // it removes the spurious divergence between two copies of the same
  // operation whose operands are equal but sit on different literals (e.g.
  // behind two independently encoded muxes), which the structural
  // approx_cache cannot see. It runs alongside the dyadic refinement below,
  // not instead of it: a witness can make unrelated operations coincide on
  // their operands, and those (valid but useless) lemmas must not starve the
  // splits that make real progress.
  const bool lazy_progress =
    config_.dyadic_lazy_congruence && add_lazy_congruence_lemmas();

  if(topo_order.size() != approximations.size())
    rebuild_topo_order();

  // Pass 1: Uncovered coarse propagation (topological with tainting).
  std::vector<bool> tainted(approximations.size(), false);
  bool pass1_progress = false;
  for(approximationt *a : topo_order)
  {
    bool upstream_tainted = false;
    for(const std::size_t u : a->upstream_deps)
    {
      if(u < tainted.size() && tainted[u])
      {
        upstream_tainted = true;
        break;
      }
    }
    if(upstream_tainted)
    {
      tainted[a->id_nr] = true;
      continue;
    }
    if(is_witness_covered(*a))
      continue;

    const bool prev_progress = progress;
    progress = false;
    check_SAT(*a);
    if(progress)
    {
      tainted[a->id_nr] = true;
      pass1_progress = true;
    }
    progress = prev_progress || progress;
  }

  if(!pass1_progress)
  {
    // Pass 2: Every op is already covered by a coarse sound cell; refine
    // spurious ops without taint starvation.
    for(approximationt *a : topo_order)
      check_SAT(*a);
  }

  progress = progress || lazy_progress;
}

bool bv_refinementt::add_lazy_congruence_lemmas()
{
  // Every approximated operator is a deterministic function of its operand
  // bits (and rounding mode): IEEE-754 arithmetic as encoded by float_utilst,
  // integer mult/div/mod, and the <math.h> functions of a fixed libm. So if
  // two approximations of the same operator see equal operands, their results
  // must be equal. The structural approx_cache enforces this when the operand
  // literals are identical; here we enforce it lazily, by value, for pairs
  // that a SAT witness shows disagreeing:
  //   (ops_a == ops_b && rm_a == rm_b) => res_a == res_b
  // The exact circuits are not functions of their operands in two cases, so
  // there is no lemma for them: a floating-point operation with a rounding
  // mode outside 0, ..., 4 (the circuit returns unconstrained bits), and
  // integer / and % with divisor zero (the result is unconstrained). The
  // rounding mode is therefore fixed to its value in the witness, and the
  // divisor required to be non-zero, in the premise.
  struct keyt
  {
    irep_idt tag;
    irep_idt type_id;
    std::size_t width = 0;
    mp_integer rm;
    std::vector<mp_integer> ops;

    bool operator<(const keyt &other) const
    {
      if(tag != other.tag)
        return tag < other.tag;
      if(type_id != other.type_id)
        return type_id < other.type_id;
      if(width != other.width)
        return width < other.width;
      if(rm != other.rm)
        return rm < other.rm;
      return ops < other.ops;
    }
  };

  std::map<keyt, approximationt *> representative;
  bool added = false;

  for(approximationt &a : approximations)
  {
    const bool is_division = a.expr.id() == ID_div || a.expr.id() == ID_mod;
    if(
      !a.rm_bv.empty() &&
      (a.rm_value < 0 || a.rm_value > ieee_floatt::ROUND_TO_AWAY))
    {
      continue;
    }
    if(is_division && a.op1_value == 0)
      continue;

    keyt key;
    if(a.expr.id() == ID_function_application)
    {
      const exprt &fn = to_function_application_expr(a.expr).function();
      key.tag = is_ssa_expr(fn) ? to_ssa_expr(fn).get_original_name()
                                : to_symbol_expr(fn).get_identifier();
    }
    else
      key.tag = a.expr.id();
    key.type_id = a.expr.type().id();
    key.width = a.result_bv.size();
    key.rm = a.rm_bv.empty() ? mp_integer(0) : a.rm_value;
    key.ops.push_back(a.op0_value);
    if(a.no_operands >= 2)
      key.ops.push_back(a.op1_value);
    if(a.no_operands >= 3)
      key.ops.push_back(a.op2_value);
    // Key commutative operators by the unordered pair of operand values, so
    // that x*y and y'*x' collide when the witness has x == x' and y == y'.
    const bool commutative = is_lazy_commutative(a);
    if(commutative && key.ops[1] < key.ops[0])
      std::swap(key.ops[0], key.ops[1]);

    const auto ins = representative.emplace(std::move(key), &a);
    if(ins.second)
      continue;

    approximationt &b = *ins.first->second;
    if(b.result_value == a.result_value)
      continue;

    // Both a and b are commutative here iff one of them is: the key fixes
    // tag, type and width. If the values match in order, the lemma for the
    // same operand order is violated by this witness; otherwise (sorted keys
    // equal, so necessarily a.op0 == b.op1 and a.op1 == b.op0) only the
    // crosswise lemma is. The two kinds of lemma are de-duplicated
    // separately, so a pair that already got one can still get the other
    // when a later witness needs it; each emitted lemma is falsified by the
    // current witness, so the refinement loop makes progress.
    const bool crosswise = commutative && !(a.op0_value == b.op0_value &&
                                            a.op1_value == b.op1_value);
    const auto pair = congruence_pair_key(a, b);
    if(crosswise)
    {
      if(!lazy_commutative_pairs.insert(pair).second)
        continue;
    }
    else if(!lazy_congruence_pairs.insert(pair).second)
      continue;

    bvt same;
    if(crosswise)
    {
      same.push_back(bv_utils.equal(a.op0_bv, b.op1_bv));
      same.push_back(bv_utils.equal(a.op1_bv, b.op0_bv));
    }
    else
    {
      for(std::size_t idx = 0; idx < a.no_operands; ++idx)
        same.push_back(bv_utils.equal(a.operand_bv(idx), b.operand_bv(idx)));
    }
    if(!a.rm_bv.empty() && !b.rm_bv.empty())
    {
      same.push_back(bv_utils.equal(a.rm_bv, b.rm_bv));
      if(!bv_utilst::is_constant(a.rm_bv))
      {
        same.push_back(bv_utils.equal(
          a.rm_bv, bv_utils.build_constant(a.rm_value, a.rm_bv.size())));
      }
    }
    if(is_division)
      same.push_back(!bv_utils.is_zero(a.op1_bv));

    prop.l_set_to_true(prop.limplies(
      prop.land(same), bv_utils.equal(a.result_bv, b.result_bv)));
    if(crosswise)
      lazy_commutative_lemmas++;
    else
      lazy_congruence_lemmas++;
    added = true;
    log.debug() << "Lazy congruence lemma " << a.id_nr << "/"
                << ins.first->first.tag << " ~ " << b.id_nr << messaget::eom;
  }

  return added;
}

/// Whether the witness-driven congruence of \p a may treat its first two
/// operands as an unordered pair.
///
/// Soundness: integer multiplication and addition are commutative functions
/// of the operand bit vectors (both operands have the result's type). IEEE-754
/// multiplication and addition under a fixed valid rounding mode are
/// commutative, and CBMC's float_utilst encoding is symmetric field by field:
/// sign is an XOR, exponents are added, significands multiplied/aligned by
/// commutative circuits (for addition the operands are first ordered by
/// magnitude), and the NaN/infinity/zero special cases are symmetric
/// predicates. The structural approx_cache already relies on the same fact.
/// Float operations whose rounding mode value in the witness is not one of
/// the five valid modes 0..4 are excluded. Minus, division, modulo, shifts
/// and libm functions are never treated as commutative.
bool bv_refinementt::is_lazy_commutative(const approximationt &a) const
{
  if(!config_.dyadic_lazy_commutative || a.no_operands != 2)
    return false;
  if(a.op0_bv.size() != a.op1_bv.size())
    return false;

  const irep_idt &id = a.expr.id();
  const irep_idt &type_id = a.expr.type().id();
  if(id == ID_mult || id == ID_plus)
    return type_id == ID_signedbv || type_id == ID_unsignedbv;
  if(id == ID_floatbv_mult || id == ID_floatbv_plus)
  {
    return type_id == ID_floatbv && !a.rm_bv.empty() && a.rm_value >= 0 &&
           a.rm_value <= ieee_floatt::ROUND_TO_AWAY;
  }
  return false;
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

void bv_refinementt::report_congruence()
{
  if(!config_.refine_congruence || config_.refine_dyadic)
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
/// With --refine-congruence-comm, for the commutative operations (integer
/// multiplication, floating-point addition and multiplication with a constant
/// rounding mode) the pairs are matched on the sorted operand values. Besides
/// the lemma for the same operand order
///   (a.op0 == b.op0 && a.op1 == b.op1 [&& a.rm == b.rm]) => a.res == b.res
/// this adds, when the model has the operand values swapped, the crosswise
/// lemma
///   (a.op0 == b.op1 && a.op1 == b.op0 [&& a.rm == b.rm]) => a.res == b.res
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
    // floating-point operations have a rounding mode
    const bool is_float_op = !a.rm_bv.empty();
    const bool is_division = id == ID_div || id == ID_mod;

    if(
      is_float_op &&
      (a.rm_value < 0 || a.rm_value > ieee_floatt::ROUND_TO_AWAY))
    {
      continue;
    }

    if(is_division && a.op1_value == 0)
      continue;

    const bool commutative =
      config_.refine_congruence_comm &&
      ((id == ID_mult && a.no_operands == 2) ||
       ((id == ID_floatbv_plus || id == ID_floatbv_mult) && is_float_op &&
        bv_utilst::is_constant(a.rm_bv)));

    const bool swap = commutative && a.op1_value < a.op0_value;
    value_keyt key{
      id,
      a.expr.type(),
      commutative,
      swap ? a.op1_value : a.op0_value,
      a.no_operands >= 2 ? (swap ? a.op0_value : a.op1_value) : mp_integer(0),
      is_float_op ? a.rm_value : mp_integer(0)};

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
      premise.push_back(bv_utils.equal(a.rm_bv, b.rm_bv));
      if(!bv_utilst::is_constant(a.rm_bv))
      {
        premise.push_back(bv_utils.equal(
          a.rm_bv, bv_utils.build_constant(a.rm_value, a.rm_bv.size())));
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
  progress = false;

  for(approximationt &approximation : this->approximations)
    check_UNSAT(approximation);
}

void bv_refinementt::log_dyadic_statistics() const
{
  std::size_t int_ops = 0;
  std::size_t float_ops = 0;
  std::size_t math_ops = 0;
  std::size_t total_cells = 0;
  unsigned max_depth = 0;
  std::size_t pure_dyadic_ops = 0;
  std::size_t fallback_ops = 0;

  for(const approximationt &a : approximations)
  {
    const irep_idt &type_id = a.expr.type().id();
    if(a.expr.id() == ID_function_application)
      math_ops++;
    else if(type_id == ID_floatbv)
      float_ops++;
    else if(
      type_id == ID_signedbv || type_id == ID_unsignedbv ||
      type_id == ID_fixedbv)
    {
      int_ops++;
    }

    total_cells += a.dyadic_splits;
    max_depth = std::max(max_depth, a.max_depth_reached);
    if(a.fell_back_to_circuit)
      fallback_ops++;
    else
      pure_dyadic_ops++;
  }

  log.statistics() << "Dyadic MRA ops: int=" << int_ops
                   << ", float=" << float_ops << ", math=" << math_ops
                   << ", total_cells=" << total_cells
                   << ", max_depth=" << max_depth
                   << ", pure_dyadic=" << pure_dyadic_ops
                   << ", circuit_fallback=" << fallback_ops
                   << ", congruence_hits=" << congruence_hits
                   << ", lazy_congruence_lemmas=" << lazy_congruence_lemmas;
  if(config_.dyadic_lazy_commutative)
  {
    log.statistics() << ", lazy_commutative_lemmas="
                     << lazy_commutative_lemmas;
  }
  log.statistics() << messaget::eom;
  if(config_.dyadic_lsb_cells)
  {
    std::size_t lsb_lemmas = 0;
    std::size_t lsb_max_k = 0;
    std::size_t lsb_exact = 0;
    for(const approximationt &a : approximations)
    {
      lsb_lemmas += a.lsb_lemmas;
      lsb_max_k = std::max(lsb_max_k, a.lsb_k);
      if(a.lsb_exact)
        lsb_exact++;
    }
    // lsb_exact operators reached k = width (the exact circuit); they are
    // also counted in circuit_fallback above
    log.statistics() << "Dyadic LSB cells: lsb lemmas " << lsb_lemmas
                     << ", max k " << lsb_max_k << ", exact " << lsb_exact
                     << messaget::eom;
  }
  if(config_.dyadic_class_lemmas)
  {
    log.statistics() << "Dyadic class lemmas: ops " << class_lemma_ops
                     << ", clauses " << class_lemma_clauses << messaget::eom;
  }
}
