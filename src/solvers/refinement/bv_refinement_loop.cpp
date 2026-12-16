/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "bv_refinement.h"

#include <util/bitvector_types.h>
#include <util/bv_arithmetic.h>
#include <util/ieee_float.h>
#include <util/xml.h>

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
  if(!post_processing_done)
  {
    log.progress() << "BV-Refinement: post-processing" << messaget::eom;
    finish_eager_conversion();
    if(config_.refine_dyadic)
      prop.set_one_shot_simplifier();
    post_processing_done = true;
  }

  log.debug() << "Solving with " << prop.solver_text() << messaget::eom;

  const bool has_assumption = assumption.is_not_nil();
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
    for(approximationt &approximation : this->approximations)
      check_SAT(approximation);
    return;
  }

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
                   << ", congruence_hits=" << congruence_hits << messaget::eom;
}
