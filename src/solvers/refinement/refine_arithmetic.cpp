/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "bv_refinement.h"
#include "float_class_lemmas.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/bv_arithmetic.h>
#include <util/expr_util.h>
#include <util/floatbv_expr.h>
#include <util/ieee_float.h>
#include <util/simplify_expr.h>
#include <util/mathematical_expr.h>
#include <util/ssa_expr.h>

#include <solvers/floatbv/float_utils.h>
#include <solvers/prop/literal_expr.h>
#include <solvers/refinement/dyadic_interval.h>
#include <solvers/sat/cnf.h>

#include <algorithm>
#include <limits>

// Parameters
#define MAX_INTEGER_UNDERAPPROX 3
#define MAX_FLOAT_UNDERAPPROX 10

namespace
{
std::optional<dyadic_math_opt>
extract_dyadic_math_op(const function_application_exprt &expr)
{
  const exprt &fn = expr.function();
  if(fn.id() != ID_symbol)
    return std::nullopt;

  const irep_idt sym_id = is_ssa_expr(fn) ? to_ssa_expr(fn).get_original_name()
                                          : to_symbol_expr(fn).get_identifier();
  return parse_dyadic_math_op(sym_id);
}

std::optional<dyadic_binary_math_opt>
extract_dyadic_binary_math_op(const function_application_exprt &expr)
{
  const exprt &fn = expr.function();
  if(fn.id() != ID_symbol)
    return std::nullopt;

  const irep_idt sym_id = is_ssa_expr(fn) ? to_ssa_expr(fn).get_original_name()
                                          : to_symbol_expr(fn).get_identifier();
  return parse_dyadic_binary_math_op(sym_id);
}

bool is_exact_power_of_two_float(const ieee_float_valuet &v)
{
  return v.is_normal() && v.get_fraction() == power(2, v.spec.f);
}

/// A floating-point constant for which an operation is cheap to bit-blast
/// exactly: NaN, infinity or zero, and, if \p allow_pow2, an exact power of
/// two (for example 1.0).
bool is_trivial_float_const(const exprt &e, bool allow_pow2)
{
  if(!e.is_constant() || e.type().id() != ID_floatbv)
    return false;

  const ieee_float_valuet v(to_constant_expr(e));
  if(v.is_NaN() || v.is_infinity() || v.is_zero())
    return true;

  return allow_pow2 && is_exact_power_of_two_float(v);
}

unsigned compute_effective_max_splits(
  unsigned max_splits,
  bool max_splits_explicit,
  const irep_idt &op_id,
  std::size_t width,
  bool is_float)
{
  if(max_splits_explicit)
    return max_splits;

  unsigned cost_cap = max_splits;
  if(is_float)
  {
    const bool is_add_sub =
      (op_id == ID_floatbv_plus || op_id == ID_floatbv_minus);
    if(width <= 32)
      cost_cap = is_add_sub ? 12u : 16u;
    else
      cost_cap = is_add_sub ? 24u : 48u;
  }
  else
  {
    cost_cap = (width <= 32) ? 16u : 32u;
  }
  return std::min(max_splits, cost_cap);
}
} // namespace

void bv_refinementt::approximationt::add_over_assumption(literalt l)
{
  // if it's a constant already, give up
  if(!l.is_constant())
    over_assumptions.push_back(literal_exprt(l));
}

void bv_refinementt::approximationt::add_under_assumption(literalt l)
{
  // if it's a constant already, give up
  if(!l.is_constant())
    under_assumptions.push_back(literal_exprt(l));
}

bvt bv_refinementt::convert_floatbv_op(const ieee_float_op_exprt &expr)
{
  if(!config_.refine_arithmetic)
    return SUB::convert_floatbv_op(expr);

  if(expr.type().id() != ID_floatbv)
    return SUB::convert_floatbv_op(expr);

  if(
    config_.refine_dyadic &&
    ieee_float_spect(to_floatbv_type(expr.type())).x86_extended)
  {
    return SUB::convert_floatbv_op(expr);
  }

  if(config_.refine_dyadic || config_.refine_trivial_bypass)
  {
    // multiplication/division by a power of two (or by zero, infinity, NaN)
    // and addition/subtraction of zero (or infinity, NaN) are exact and
    // cheap: no abstraction
    const irep_idt &id = expr.id();
    if(id == ID_floatbv_mult)
    {
      if(
        is_trivial_float_const(expr.lhs(), true) ||
        is_trivial_float_const(expr.rhs(), true))
        return SUB::convert_floatbv_op(expr);
    }
    else if(id == ID_floatbv_div)
    {
      if(
        is_trivial_float_const(expr.lhs(), false) ||
        is_trivial_float_const(expr.rhs(), true))
        return SUB::convert_floatbv_op(expr);
    }
    else if(id == ID_floatbv_plus || id == ID_floatbv_minus)
    {
      if(
        is_trivial_float_const(expr.lhs(), false) ||
        is_trivial_float_const(expr.rhs(), false))
        return SUB::convert_floatbv_op(expr);
    }
  }

  bvt bv;
  add_approximation(expr, bv);
  return bv;
}

bvt bv_refinementt::convert_floatbv_fma(const floatbv_fma_exprt &expr)
{
  if(!config_.refine_dyadic || expr.type().id() != ID_floatbv)
    return SUB::convert_floatbv_fma(expr);

  if(ieee_float_spect(to_floatbv_type(expr.type())).x86_extended)
    return SUB::convert_floatbv_fma(expr);

  if(
    is_trivial_float_const(expr.op_multiply_lhs(), false) ||
    is_trivial_float_const(expr.op_multiply_rhs(), false))
  {
    return SUB::convert_floatbv_fma(expr);
  }

  bvt bv;
  add_approximation(expr, bv);
  return bv;
}

bvt bv_refinementt::convert_function_application(
  const function_application_exprt &expr)
{
  if(config_.refine_dyadic && expr.type().id() == ID_floatbv)
  {
    const bool is_unary_math =
      expr.arguments().size() == 1 && extract_dyadic_math_op(expr).has_value();
    const bool is_binary_math = expr.arguments().size() == 2 &&
                                extract_dyadic_binary_math_op(expr).has_value();
    if(is_unary_math || is_binary_math)
    {
      const ieee_float_spect spec(to_floatbv_type(expr.type()));
      if(
        spec == ieee_float_spect::single_precision() ||
        spec == ieee_float_spect::double_precision())
      {
        bvt bv;
        add_approximation(expr, bv);
        return bv;
      }
    }
  }

  return SUB::convert_function_application(expr);
}

bvt bv_refinementt::convert_mult(const mult_exprt &expr)
{
  if(!config_.refine_arithmetic || expr.type().id() == ID_fixedbv)
    return SUB::convert_mult(expr);

  // we catch any multiplication
  // unless it involves a constant

  const exprt::operandst &operands = expr.operands();

  const typet &type = expr.type();

  PRECONDITION(operands.size() >= 2);

  if(operands.size() > 2)
    return convert_mult(to_mult_expr(make_binary(expr))); // make binary

  // we keep multiplication by a constant for integers
  if(type.id() != ID_floatbv)
    if(operands[0].is_constant() || operands[1].is_constant())
      return SUB::convert_mult(expr);

  const std::size_t prev_approx_count = approximations.size();
  bvt bv;
  approximationt &a = add_approximation(expr, bv);

  // initially, we have a partial interpretation for integers
  if(
    approximations.size() > prev_approx_count &&
    (type.id() == ID_signedbv || type.id() == ID_unsignedbv))
  {
    // x*0==0 and 0*x==0
    literalt op0_zero = bv_utils.is_zero(a.op0_bv);
    literalt op1_zero = bv_utils.is_zero(a.op1_bv);
    literalt res_zero = bv_utils.is_zero(a.result_bv);
    prop.l_set_to_true(prop.limplies(prop.lor(op0_zero, op1_zero), res_zero));

    // x*1==x and 1*x==x
    literalt op0_one = bv_utils.is_one(a.op0_bv);
    literalt op1_one = bv_utils.is_one(a.op1_bv);
    literalt res_op0 = bv_utils.equal(a.op0_bv, a.result_bv);
    literalt res_op1 = bv_utils.equal(a.op1_bv, a.result_bv);
    prop.l_set_to_true(prop.limplies(op0_one, res_op1));
    prop.l_set_to_true(prop.limplies(op1_one, res_op0));
  }

  return bv;
}

bvt bv_refinementt::convert_div(const div_exprt &expr)
{
  if(!config_.refine_arithmetic || expr.type().id() == ID_fixedbv)
    return SUB::convert_div(expr);

  // we catch any division
  // unless it's integer division by a constant

  PRECONDITION(expr.operands().size() == 2);

  if(expr.op1().is_constant())
    return SUB::convert_div(expr);

  bvt bv;
  add_approximation(expr, bv);
  return bv;
}

bvt bv_refinementt::convert_mod(const mod_exprt &expr)
{
  if(!config_.refine_arithmetic || expr.type().id() == ID_fixedbv)
    return SUB::convert_mod(expr);

  // we catch any mod
  // unless it's integer + constant

  PRECONDITION(expr.operands().size() == 2);

  if(expr.op1().is_constant())
    return SUB::convert_mod(expr);

  bvt bv;
  add_approximation(expr, bv);
  return bv;
}

void bv_refinementt::get_values(approximationt &a)
{
  if(a.no_operands == 1)
    a.op0_value = get_value(a.op0_bv);
  else if(a.no_operands == 2)
  {
    a.op0_value = get_value(a.op0_bv);
    a.op1_value = get_value(a.op1_bv);
  }
  else if(a.no_operands == 3)
  {
    a.op0_value = get_value(a.op0_bv);
    a.op1_value = get_value(a.op1_bv);
    a.op2_value = get_value(a.op2_bv);
  }
  else
    UNREACHABLE;

  if(!a.rm_bv.empty())
    a.rm_value = get_value(a.rm_bv);

  a.result_value = get_value(a.result_bv);
}

/// inspect if satisfying assignment extends to original formula, otherwise
/// refine overapproximation
void bv_refinementt::check_SAT(approximationt &a)
{
  // see if the satisfying assignment is spurious in any way

  const typet &type = a.expr.type();

  if(type.id() == ID_floatbv)
  {
    if(a.over_state == MAX_STATE)
      return;

    ieee_float_spect spec(to_floatbv_type(type));

    const auto emit_full_float_circuit = [&]()
    {
      a.over_assumptions.clear();
      if(config_.refine_dyadic && !a.cell_active_lit.is_constant())
        prop.l_set_to_true(!a.cell_active_lit);
      a.over_state = MAX_STATE;

      float_utilst float_utils(prop);
      float_utils.spec = spec;
      float_utils.set_rounding_mode(a.rm_bv);

      bvt r;
      if(a.expr.id() == ID_floatbv_plus)
        r = float_utils.add(a.op0_bv, a.op1_bv);
      else if(a.expr.id() == ID_floatbv_minus)
        r = float_utils.sub(a.op0_bv, a.op1_bv);
      else if(a.expr.id() == ID_floatbv_mult)
        r = float_utils.mul(a.op0_bv, a.op1_bv);
      else if(a.expr.id() == ID_floatbv_div)
        r = float_utils.div(a.op0_bv, a.op1_bv);
      else if(a.expr.id() == ID_floatbv_fma)
        r = float_utils.fma(a.op0_bv, a.op1_bv, a.op2_bv);
      else
        UNREACHABLE;

      CHECK_RETURN(r.size() == a.result_bv.size());
      bv_utils.set_equal(r, a.result_bv);
    };

    if(config_.refine_dyadic)
    {
      if(a.expr.id() == ID_function_application && a.no_operands == 1)
      {
        const auto math_op_opt =
          extract_dyadic_math_op(to_function_application_expr(a.expr));
        INVARIANT(
          math_op_opt.has_value(),
          "approximated 1D function_application must be a dyadic math symbol");
        const dyadic_math_opt math_op = *math_op_opt;

        const float_dyadic_cellt point_cell =
          make_float_dyadic_cell(spec, a.op0_value, spec.f);
        const float_boundt point_bound = compute_unary_math_bounds(
          math_op, point_cell, config_.dyadic_libm_ulp, config_.dyadic_linear);

        ieee_float_valuet witness_val(spec);
        witness_val.unpack(a.result_value);

        if(!point_bound.excludes_witness(witness_val))
          return;

        const unsigned width = static_cast<unsigned>(spec.width());
        const unsigned exp_end = static_cast<unsigned>(1 + spec.e);
        unsigned d = config_.dyadic_initial_bits.has_value()
                       ? std::min(width, exp_end + *config_.dyadic_initial_bits)
                       : 1u;

        while(true)
        {
          const float_dyadic_cellt cell =
            make_float_prefix_cell(spec, a.op0_value, d);
          const dyadic_cell_keyt key{
            {cell.prefix_bits, 0u, 0u},
            mp_integer(0),
            {static_cast<unsigned>(cell.cell_class), 0u, 0u},
            {cell.key, 0, 0}};

          if(a.emitted_cells.count(key) == 0)
          {
            const float_boundt bound = compute_unary_math_bounds(
              math_op, cell, config_.dyadic_libm_ulp, config_.dyadic_linear);

            if(bound.excludes_unary_witness(a.op0_value, witness_val))
            {
              float_utilst float_utils(prop);
              float_utils.spec = spec;

              const literalt in_cell = encode_float_dyadic_cell(
                prop, float_utils, a.op0_bv, cell, a.op0_value);

              literalt rhs;
              switch(bound.kind)
              {
              case float_boundt::kindt::EXACT_NAN:
                rhs = bv_utils.equal(
                  a.result_bv,
                  float_utils.build_constant(ieee_float_valuet::NaN(spec)));
                break;
              case float_boundt::kindt::EXACT_BITS:
                rhs = bv_utils.equal(
                  a.result_bv, float_utils.build_constant(bound.lo));
                break;
              case float_boundt::kindt::INTERVAL:
                rhs = prop.land(
                  float_utils.relation(
                    float_utils.build_constant(bound.lo),
                    float_utilst::relt::LE,
                    a.result_bv),
                  float_utils.relation(
                    a.result_bv,
                    float_utilst::relt::LE,
                    float_utils.build_constant(bound.hi)));
                if(bound.linear.active)
                {
                  const std::size_t w_calc = spec.f + 8;
                  const bvt u_bv(
                    a.op0_bv.begin(), a.op0_bv.begin() + bound.linear.u_bits);
                  const bvt u_ext = bv_utils.zero_extension(u_bv, w_calc);

                  unsigned aq = static_cast<unsigned>(
                    bound.linear.q < 0 ? -bound.linear.q : bound.linear.q);
                  std::vector<std::size_t> shift_bits;
                  for(std::size_t bit = 0; aq != 0; ++bit, aq >>= 1)
                  {
                    if((aq & 1u) != 0)
                      shift_bits.push_back(bit);
                  }
                  INVARIANT(
                    !shift_bits.empty() && shift_bits.size() <= 2,
                    "linear wavelet slope q must be 2-bit sparse");
                  bvt prod = bv_utils.shift(
                    u_ext, bv_utilst::shiftt::SHIFT_LEFT, shift_bits[0]);
                  if(shift_bits.size() == 2)
                  {
                    prod = bv_utils.add(
                      prod,
                      bv_utils.shift(
                        u_ext, bv_utilst::shiftt::SHIFT_LEFT, shift_bits[1]));
                  }

                  const bvt l_hat = bv_utils.shift(
                    prod,
                    bv_utilst::shiftt::SHIFT_LRIGHT,
                    bound.linear.shift_r);
                  const bvt my_ext = bv_utils.zero_extension(
                    float_utils.get_fraction(a.result_bv), w_calc);
                  const bvt diff = (bound.linear.q > 0)
                                     ? bv_utils.sub(my_ext, l_hat)
                                     : bv_utils.add(my_ext, l_hat);

                  const literalt lin_lo = bv_utils.rel(
                    bv_utils.build_constant(bound.linear.c_lo, w_calc),
                    ID_le,
                    diff,
                    bv_utilst::representationt::SIGNED);
                  const literalt lin_hi = bv_utils.rel(
                    diff,
                    ID_le,
                    bv_utils.build_constant(bound.linear.c_hi, w_calc),
                    bv_utilst::representationt::SIGNED);
                  rhs = prop.land(rhs, prop.land(lin_lo, lin_hi));
                }
                if(bound.may_be_nan)
                  rhs = prop.lor(float_utils.is_NaN(a.result_bv), rhs);
                break;
              }

              prop.l_set_to_true(
                prop.limplies(prop.land(a.cell_active_lit, in_cell), rhs));
              a.emitted_cells.insert(key);
              {
                approximationt::emitted_boxt box;
                box.is_float = true;
                box.has_rm = false;
                box.n = 1;
                box.float_cells[0] = cell;
                a.emitted_boxes.push_back(box);
              }
              a.dyadic_splits++;
              a.max_depth_reached =
                std::max(a.max_depth_reached, cell.prefix_bits);
              if(a.over_state < MAX_STATE - 1)
                a.over_state++;
              progress = true;
              log.status() << "Found spurious '" << a.as_string()
                           << "' (1D math dyadic prefix " << cell.prefix_bits
                           << ", splits " << a.dyadic_splits << ")"
                           << messaget::eom;
              return;
            }
          }

          INVARIANT(
            d < width,
            "1D unary math bound at full width must exclude spurious witness");
          if(d < exp_end)
            d = d + 1;
          else
            d = std::min(width, d + config_.dyadic_step_bits);
        }
      }

      if(a.expr.id() == ID_function_application && a.no_operands == 2)
      {
        const auto bin_op_opt =
          extract_dyadic_binary_math_op(to_function_application_expr(a.expr));
        INVARIANT(
          bin_op_opt.has_value(),
          "approximated 2D function_application must be a dyadic math symbol");
        const dyadic_binary_math_opt bin_op = *bin_op_opt;

        const float_dyadic_cellt point_c0 =
          make_float_dyadic_cell(spec, a.op0_value, spec.f);
        const float_dyadic_cellt point_c1 =
          make_float_dyadic_cell(spec, a.op1_value, spec.f);
        const float_boundt point_bound = compute_binary_math_bounds(
          bin_op, point_c0, point_c1, config_.dyadic_libm_ulp);

        ieee_float_valuet witness_val(spec);
        witness_val.unpack(a.result_value);

        if(!point_bound.excludes_witness(witness_val))
          return;

        const unsigned width = static_cast<unsigned>(spec.width());
        const unsigned exp_end = static_cast<unsigned>(1 + spec.e);
        const std::array<bool, 2> is_const = {
          bv_utilst::is_constant(a.op0_bv), bv_utilst::is_constant(a.op1_bv)};
        const mp_integer vals[2] = {a.op0_value, a.op1_value};

        bool all_finite = true;
        for(std::size_t idx = 0; idx < 2; ++idx)
        {
          ieee_float_valuet iv(spec);
          iv.unpack(vals[idx]);
          if(iv.is_NaN() || iv.is_infinity())
          {
            all_finite = false;
            break;
          }
        }

        const bool use_ladder =
          all_finite && !config_.dyadic_initial_bits.has_value();

        const auto build_2d_ladder = [&](const std::array<unsigned, 2> &levels)
          -> std::pair<std::vector<float_dyadic_cellt>, dyadic_cell_keyt>
        {
          std::vector<float_dyadic_cellt> cells;
          cells.reserve(2);
          dyadic_cell_keyt key;
          for(std::size_t idx = 0; idx < 2; ++idx)
          {
            if(is_const[idx])
              cells.push_back(make_float_prefix_cell(spec, vals[idx], width));
            else
              cells.push_back(
                make_float_ladder_cell(spec, vals[idx], false, levels[idx]));
            key.depths[idx] = cells.back().prefix_bits;
            key.classes[idx] = static_cast<unsigned>(cells.back().cell_class);
            key.keys[idx] = cells.back().key;
          }
          return {std::move(cells), std::move(key)};
        };

        bool found = false;
        std::array<unsigned, 2> best_levels = {0u, 0u};
        std::vector<float_dyadic_cellt> best_cells;
        dyadic_cell_keyt best_key;
        float_boundt best_bound;
        unsigned reported_depth = 0;

        if(use_ladder)
        {
          const unsigned max_level =
            FLOAT_LADDER_INTERVAL_LEVELS +
            (spec.f > 17 ? static_cast<unsigned>(spec.f - 17) : 0u);
          unsigned lvl = 0u;
          while(true)
          {
            const std::array<unsigned, 2> levels = {lvl, lvl};
            auto [cells, key] = build_2d_ladder(levels);
            if(a.emitted_cells.count(key) == 0)
            {
              const float_boundt bound = compute_binary_math_bounds(
                bin_op, cells[0], cells[1], config_.dyadic_libm_ulp);
              if(bound.excludes_witness(witness_val))
              {
                found = true;
                best_levels = levels;
                best_cells = std::move(cells);
                best_key = std::move(key);
                best_bound = bound;
                break;
              }
            }
            if(lvl >= max_level)
              break;
            if(lvl < FLOAT_LADDER_INTERVAL_LEVELS)
              lvl = lvl + 1;
            else
              lvl = std::min(max_level, lvl + config_.dyadic_step_bits);
          }

          if(found)
          {
            for(std::size_t step_i = 0; step_i < 2; ++step_i)
            {
              const std::size_t idx = (a.dyadic_splits + step_i) % 2;
              if(is_const[idx] || best_levels[idx] == 0u)
                continue;

              bool picked_low = false;
              for(unsigned cand_l = 0u;
                  cand_l < 4u && cand_l < best_levels[idx];
                  ++cand_l)
              {
                std::array<unsigned, 2> cand_levels = best_levels;
                cand_levels[idx] = cand_l;
                auto [cand_cells, cand_key] = build_2d_ladder(cand_levels);
                if(a.emitted_cells.count(cand_key) == 0)
                {
                  const float_boundt cand_bound = compute_binary_math_bounds(
                    bin_op,
                    cand_cells[0],
                    cand_cells[1],
                    config_.dyadic_libm_ulp);
                  if(cand_bound.excludes_witness(witness_val))
                  {
                    best_levels = cand_levels;
                    best_cells = std::move(cand_cells);
                    best_key = std::move(cand_key);
                    best_bound = cand_bound;
                    picked_low = true;
                    break;
                  }
                }
              }

              if(picked_low || best_levels[idx] <= 4u)
                continue;

              unsigned lo = 4u;
              unsigned hi = best_levels[idx];
              while(lo < hi)
              {
                const unsigned mid = lo + (hi - lo) / 2;
                std::array<unsigned, 2> cand_levels = best_levels;
                cand_levels[idx] = mid;
                auto [cand_cells, cand_key] = build_2d_ladder(cand_levels);
                if(a.emitted_cells.count(cand_key) == 0)
                {
                  const float_boundt cand_bound = compute_binary_math_bounds(
                    bin_op,
                    cand_cells[0],
                    cand_cells[1],
                    config_.dyadic_libm_ulp);
                  if(cand_bound.excludes_witness(witness_val))
                  {
                    best_levels = cand_levels;
                    best_cells = std::move(cand_cells);
                    best_key = std::move(cand_key);
                    best_bound = cand_bound;
                    hi = mid;
                    continue;
                  }
                }
                lo = mid + 1;
              }
            }

            for(std::size_t idx = 0; idx < 2; ++idx)
            {
              if(!is_const[idx])
              {
                const unsigned d_rep = best_cells[idx].prefix_bits > 0
                                         ? best_cells[idx].prefix_bits
                                         : best_levels[idx];
                reported_depth = std::max(reported_depth, d_rep);
              }
            }
          }
        }
        else
        {
          const unsigned d_init =
            config_.dyadic_initial_bits.has_value()
              ? std::min(width, exp_end + *config_.dyadic_initial_bits)
              : 1u;

          const auto build_2d_prefix =
            [&](const std::array<unsigned, 2> &depths)
            -> std::pair<std::vector<float_dyadic_cellt>, dyadic_cell_keyt>
          {
            std::vector<float_dyadic_cellt> cells;
            cells.reserve(2);
            dyadic_cell_keyt key;
            for(std::size_t idx = 0; idx < 2; ++idx)
            {
              const unsigned eff_d = is_const[idx] ? width : depths[idx];
              cells.push_back(make_float_prefix_cell(spec, vals[idx], eff_d));
              key.depths[idx] = cells.back().prefix_bits;
              key.classes[idx] = static_cast<unsigned>(cells.back().cell_class);
              key.keys[idx] = cells.back().key;
            }
            return {std::move(cells), std::move(key)};
          };

          std::array<unsigned, 2> best_depths = {d_init, d_init};
          unsigned d = d_init;
          while(true)
          {
            const std::array<unsigned, 2> depths = {d, d};
            auto [cells, key] = build_2d_prefix(depths);
            if(a.emitted_cells.count(key) == 0)
            {
              const float_boundt bound = compute_binary_math_bounds(
                bin_op, cells[0], cells[1], config_.dyadic_libm_ulp);
              if(bound.excludes_witness(witness_val))
              {
                found = true;
                best_depths = depths;
                best_cells = std::move(cells);
                best_key = std::move(key);
                best_bound = bound;
                break;
              }
            }
            if(d >= width)
              break;
            if(d < exp_end)
              d = d + 1;
            else
              d = std::min(width, d + config_.dyadic_step_bits);
          }

          if(found)
          {
            for(std::size_t step_i = 0; step_i < 2; ++step_i)
            {
              const std::size_t idx = (a.dyadic_splits + step_i) % 2;
              if(
                is_const[idx] ||
                best_cells[idx].cell_class !=
                  float_cell_classt::FINITE_NONZERO ||
                best_depths[idx] <= d_init)
              {
                continue;
              }

              unsigned lo = d_init;
              unsigned hi = best_depths[idx];
              while(lo < hi)
              {
                const unsigned mid = lo + (hi - lo) / 2;
                std::array<unsigned, 2> cand_depths = best_depths;
                cand_depths[idx] = mid;
                auto [cand_cells, cand_key] = build_2d_prefix(cand_depths);
                if(a.emitted_cells.count(cand_key) == 0)
                {
                  const float_boundt cand_bound = compute_binary_math_bounds(
                    bin_op,
                    cand_cells[0],
                    cand_cells[1],
                    config_.dyadic_libm_ulp);
                  if(cand_bound.excludes_witness(witness_val))
                  {
                    best_depths = cand_depths;
                    best_cells = std::move(cand_cells);
                    best_key = std::move(cand_key);
                    best_bound = cand_bound;
                    hi = mid;
                    continue;
                  }
                }
                lo = mid + 1;
              }
            }

            for(std::size_t idx = 0; idx < 2; ++idx)
            {
              if(
                !is_const[idx] &&
                best_cells[idx].cell_class == float_cell_classt::FINITE_NONZERO)
              {
                reported_depth =
                  std::max(reported_depth, best_cells[idx].prefix_bits);
              }
            }
          }
        }

        INVARIANT(
          found,
          "2D binary math bound at full precision must exclude spurious "
          "witness");

        float_utilst float_utils(prop);
        float_utils.spec = spec;

        const auto emit_2d_math_lemma =
          [&](
            const std::vector<float_dyadic_cellt> &cells,
            const float_boundt &bound,
            const dyadic_cell_keyt &key)
        {
          const literalt in_cell = prop.land(
            encode_float_dyadic_cell(
              prop, float_utils, a.op0_bv, cells[0], vals[0]),
            encode_float_dyadic_cell(
              prop, float_utils, a.op1_bv, cells[1], vals[1]));

          literalt rhs;
          switch(bound.kind)
          {
          case float_boundt::kindt::EXACT_NAN:
            rhs = bv_utils.equal(
              a.result_bv,
              float_utils.build_constant(ieee_float_valuet::NaN(spec)));
            break;
          case float_boundt::kindt::EXACT_BITS:
            rhs =
              bv_utils.equal(a.result_bv, float_utils.build_constant(bound.lo));
            break;
          case float_boundt::kindt::INTERVAL:
            rhs = prop.land(
              float_utils.relation(
                float_utils.build_constant(bound.lo),
                float_utilst::relt::LE,
                a.result_bv),
              float_utils.relation(
                a.result_bv,
                float_utilst::relt::LE,
                float_utils.build_constant(bound.hi)));
            if(bound.may_be_nan)
              rhs = prop.lor(float_utils.is_NaN(a.result_bv), rhs);
            break;
          }

          prop.l_set_to_true(
            prop.limplies(prop.land(a.cell_active_lit, in_cell), rhs));
          a.emitted_cells.insert(key);
          approximationt::emitted_boxt box;
          box.is_float = true;
          box.has_rm = false;
          box.n = 2;
          box.float_cells[0] = cells[0];
          box.float_cells[1] = cells[1];
          a.emitted_boxes.push_back(box);
          a.dyadic_splits++;
        };

        if(
          use_ladder && ((!is_const[0] && best_levels[0] > 0u) ||
                         (!is_const[1] && best_levels[1] > 0u)))
        {
          auto [lvl0_cells, lvl0_key] = build_2d_ladder({0u, 0u});
          if(a.emitted_cells.count(lvl0_key) == 0)
          {
            const float_boundt lvl0_bound = compute_binary_math_bounds(
              bin_op, lvl0_cells[0], lvl0_cells[1], config_.dyadic_libm_ulp);
            emit_2d_math_lemma(lvl0_cells, lvl0_bound, lvl0_key);
          }
        }

        emit_2d_math_lemma(best_cells, best_bound, best_key);
        a.max_depth_reached = std::max(a.max_depth_reached, reported_depth);
        if(a.over_state < MAX_STATE - 1)
          a.over_state++;
        progress = true;
        log.status() << "Found spurious '" << a.as_string()
                     << "' (2D math dyadic depth " << reported_depth
                     << ", splits " << a.dyadic_splits << ")" << messaget::eom;
        return;
      }

      if(a.rm_value >= 4)
      {
        emit_full_float_circuit();
        a.fell_back_to_circuit = true;
        progress = true;
        return;
      }

      const ieee_floatt::rounding_modet rounding_mode =
        static_cast<ieee_floatt::rounding_modet>(
          numeric_cast_v<std::size_t>(a.rm_value));

      ieee_float_valuet exact(spec);
      if(a.expr.id() == ID_floatbv_fma)
      {
        ieee_float_valuet o0(spec), o1(spec), o2(spec);
        o0.unpack(a.op0_value);
        o1.unpack(a.op1_value);
        o2.unpack(a.op2_value);
        exact = ieee_float_eval_fma(o0, o1, o2, rounding_mode);
      }
      else if(a.expr.id() == ID_floatbv_div)
      {
        ieee_float_valuet o0(spec), o1(spec);
        o0.unpack(a.op0_value);
        o1.unpack(a.op1_value);
        exact = ieee_float_eval_div(o0, o1, rounding_mode);
      }
      else
      {
        ieee_floatt o0(spec, rounding_mode), o1(spec, rounding_mode);
        o0.unpack(a.op0_value);
        o1.unpack(a.op1_value);
        if(a.expr.id() == ID_floatbv_plus)
          o0 += o1;
        else if(a.expr.id() == ID_floatbv_minus)
          o0 -= o1;
        else if(a.expr.id() == ID_floatbv_mult)
          o0 *= o1;
        else
          UNREACHABLE;
        exact = o0;
      }

      if(exact.is_NaN())
        exact = ieee_float_valuet::NaN(spec);

      if(exact.pack() == a.result_value)
        return;

      ieee_float_valuet witness_val(spec);
      witness_val.unpack(a.result_value);

      const bool rm_is_const = bv_utilst::is_constant(a.rm_bv);
      const mp_integer rm_key = rm_is_const ? mp_integer(0) : a.rm_value;

      const unsigned width = static_cast<unsigned>(spec.width());
      const unsigned exp_end = static_cast<unsigned>(1 + spec.e);
      std::array<bool, 3> is_const = {false, false, false};
      for(std::size_t idx = 0; idx < a.no_operands; ++idx)
        is_const[idx] = bv_utilst::is_constant(a.operand_bv(idx));

      const mp_integer vals[3] = {a.op0_value, a.op1_value, a.op2_value};
      bool all_finite = true;
      for(std::size_t idx = 0; idx < a.no_operands; ++idx)
      {
        ieee_float_valuet iv(spec);
        iv.unpack(vals[idx]);
        if(iv.is_NaN() || iv.is_infinity())
        {
          all_finite = false;
          break;
        }
      }

      const bool use_ladder = all_finite &&
                              !config_.dyadic_initial_bits.has_value() &&
                              (spec == ieee_float_spect::single_precision() ||
                               spec == ieee_float_spect::double_precision());

      std::array<bool, 3> allow_zero = {true, true, true};
      if(a.expr.id() == ID_floatbv_div)
      {
        allow_zero[1] = false;
        ieee_float_valuet iv1(spec);
        iv1.unpack(vals[1]);
        if(iv1.is_zero())
          allow_zero[0] = false;
      }

      const auto build_ladder_cells_and_key =
        [&](const std::array<unsigned, 3> &levels)
        -> std::pair<std::vector<float_dyadic_cellt>, dyadic_cell_keyt>
      {
        std::vector<float_dyadic_cellt> cells;
        cells.reserve(a.no_operands);
        dyadic_cell_keyt key;
        key.rm = rm_key;

        for(std::size_t idx = 0; idx < a.no_operands; ++idx)
        {
          if(is_const[idx])
            cells.push_back(make_float_prefix_cell(spec, vals[idx], width));
          else
            cells.push_back(make_float_ladder_cell(
              spec, vals[idx], allow_zero[idx], levels[idx]));
          key.depths[idx] = cells.back().prefix_bits;
          key.classes[idx] = static_cast<unsigned>(cells.back().cell_class);
          key.keys[idx] = cells.back().key;
        }
        return {std::move(cells), std::move(key)};
      };

      bool found = false;
      std::array<unsigned, 3> best_levels = {0u, 0u, 0u};
      std::vector<float_dyadic_cellt> best_cells;
      dyadic_cell_keyt best_key;
      float_boundt best_bound;
      bool is_fine = false;
      bool is_full_depth = false;
      bool is_deep = false;
      unsigned reported_depth = 0;

      if(use_ladder)
      {
        const unsigned max_level =
          FLOAT_LADDER_INTERVAL_LEVELS +
          (spec.f > 17 ? static_cast<unsigned>(spec.f - 17) : 0u);

        unsigned lvl = 0u;
        while(true)
        {
          const std::array<unsigned, 3> levels = {lvl, lvl, lvl};
          auto [cells, key] = build_ladder_cells_and_key(levels);
          if(a.emitted_cells.count(key) == 0)
          {
            const float_boundt bound =
              compute_float_op_bounds(a.expr.id(), cells, rounding_mode);
            if(bound.excludes_witness(witness_val))
            {
              found = true;
              best_levels = levels;
              best_cells = std::move(cells);
              best_key = std::move(key);
              best_bound = bound;
              break;
            }
          }
          if(lvl >= max_level)
            break;
          if(lvl < FLOAT_LADDER_INTERVAL_LEVELS)
            lvl = lvl + 1;
          else
            lvl = std::min(max_level, lvl + config_.dyadic_step_bits);
        }

        if(found)
        {
          for(std::size_t step_i = 0; step_i < a.no_operands; ++step_i)
          {
            const std::size_t idx = (a.dyadic_splits + step_i) % a.no_operands;
            if(is_const[idx] || best_levels[idx] == 0u)
              continue;

            bool picked_low = false;
            for(unsigned cand_l = 0u; cand_l < 4u && cand_l < best_levels[idx];
                ++cand_l)
            {
              std::array<unsigned, 3> cand_levels = best_levels;
              cand_levels[idx] = cand_l;
              auto [cand_cells, cand_key] =
                build_ladder_cells_and_key(cand_levels);
              if(a.emitted_cells.count(cand_key) == 0)
              {
                const float_boundt cand_bound = compute_float_op_bounds(
                  a.expr.id(), cand_cells, rounding_mode);
                if(cand_bound.excludes_witness(witness_val))
                {
                  best_levels = cand_levels;
                  best_cells = std::move(cand_cells);
                  best_key = std::move(cand_key);
                  best_bound = cand_bound;
                  picked_low = true;
                  break;
                }
              }
            }

            if(picked_low || best_levels[idx] <= 4u)
              continue;

            unsigned lo = 4u;
            unsigned hi = best_levels[idx];
            while(lo < hi)
            {
              const unsigned mid = lo + (hi - lo) / 2;
              std::array<unsigned, 3> cand_levels = best_levels;
              cand_levels[idx] = mid;
              auto [cand_cells, cand_key] =
                build_ladder_cells_and_key(cand_levels);
              if(a.emitted_cells.count(cand_key) == 0)
              {
                const float_boundt cand_bound = compute_float_op_bounds(
                  a.expr.id(), cand_cells, rounding_mode);
                if(cand_bound.excludes_witness(witness_val))
                {
                  best_levels = cand_levels;
                  best_cells = std::move(cand_cells);
                  best_key = std::move(cand_key);
                  best_bound = cand_bound;
                  hi = mid;
                  continue;
                }
              }
              lo = mid + 1;
            }
          }
        }

        unsigned nonconst_count = 0;
        unsigned min_nonconst_lvl = max_level;
        unsigned max_nonconst_lvl = 0;
        if(found)
        {
          for(std::size_t idx = 0; idx < a.no_operands; ++idx)
          {
            if(!is_const[idx])
            {
              nonconst_count++;
              min_nonconst_lvl = std::min(min_nonconst_lvl, best_levels[idx]);
              max_nonconst_lvl = std::max(max_nonconst_lvl, best_levels[idx]);
              const unsigned d_rep = best_cells[idx].prefix_bits > 0
                                       ? best_cells[idx].prefix_bits
                                       : best_levels[idx];
              reported_depth = std::max(reported_depth, d_rep);
            }
          }
        }

        is_fine = (nonconst_count > 0 && max_nonconst_lvl >= 2u);
        is_full_depth =
          (nonconst_count > 0 && max_nonconst_lvl >= max_level &&
           (nonconst_count == 1 || min_nonconst_lvl >= 10u));
        is_deep = (nonconst_count >= 2 && max_nonconst_lvl >= 16u) ||
                  (nonconst_count == 1 &&
                   max_nonconst_lvl >= FLOAT_LADDER_INTERVAL_LEVELS);
      }
      else
      {
        const unsigned d_init =
          config_.dyadic_initial_bits.has_value()
            ? std::min(width, exp_end + *config_.dyadic_initial_bits)
            : 1u;

        const auto build_cells_and_key =
          [&](const std::array<unsigned, 3> &depths)
          -> std::pair<std::vector<float_dyadic_cellt>, dyadic_cell_keyt>
        {
          std::vector<float_dyadic_cellt> cells;
          cells.reserve(a.no_operands);
          dyadic_cell_keyt key;
          key.rm = rm_key;

          for(std::size_t idx = 0; idx < a.no_operands; ++idx)
          {
            const unsigned eff_d = is_const[idx] ? width : depths[idx];
            cells.push_back(make_float_prefix_cell(spec, vals[idx], eff_d));
            key.depths[idx] = cells.back().prefix_bits;
            key.classes[idx] = static_cast<unsigned>(cells.back().cell_class);
            key.keys[idx] = cells.back().key;
          }
          return {std::move(cells), std::move(key)};
        };

        std::array<unsigned, 3> best_depths = {d_init, d_init, d_init};
        unsigned d = d_init;
        while(true)
        {
          const std::array<unsigned, 3> depths = {d, d, d};
          auto [cells, key] = build_cells_and_key(depths);
          if(a.emitted_cells.count(key) == 0)
          {
            const float_boundt bound =
              compute_float_op_bounds(a.expr.id(), cells, rounding_mode);

            if(bound.excludes_witness(witness_val))
            {
              found = true;
              best_depths = depths;
              best_cells = std::move(cells);
              best_key = std::move(key);
              best_bound = bound;
              break;
            }
          }

          if(d >= width)
            break;
          if(d < exp_end)
            d = d + 1;
          else
            d = std::min(width, d + config_.dyadic_step_bits);
        }

        if(found)
        {
          for(std::size_t step_i = 0; step_i < a.no_operands; ++step_i)
          {
            const std::size_t idx = (a.dyadic_splits + step_i) % a.no_operands;
            if(
              is_const[idx] ||
              best_cells[idx].cell_class != float_cell_classt::FINITE_NONZERO ||
              best_depths[idx] <= d_init)
            {
              continue;
            }

            unsigned lo = d_init;
            unsigned hi = best_depths[idx];
            while(lo < hi)
            {
              const unsigned mid = lo + (hi - lo) / 2;
              std::array<unsigned, 3> cand_depths = best_depths;
              cand_depths[idx] = mid;
              auto [cand_cells, cand_key] = build_cells_and_key(cand_depths);
              if(a.emitted_cells.count(cand_key) == 0)
              {
                const float_boundt cand_bound = compute_float_op_bounds(
                  a.expr.id(), cand_cells, rounding_mode);
                if(cand_bound.excludes_witness(witness_val))
                {
                  best_depths = cand_depths;
                  best_cells = std::move(cand_cells);
                  best_key = std::move(cand_key);
                  best_bound = cand_bound;
                  hi = mid;
                  continue;
                }
              }
              lo = mid + 1;
            }
          }
        }

        unsigned nonconst_count = 0;
        unsigned min_nonconst_d = width;
        unsigned max_nonconst_d = 0;
        if(found)
        {
          for(std::size_t idx = 0; idx < a.no_operands; ++idx)
          {
            if(
              !is_const[idx] &&
              best_cells[idx].cell_class == float_cell_classt::FINITE_NONZERO)
            {
              nonconst_count++;
              min_nonconst_d =
                std::min(min_nonconst_d, best_cells[idx].prefix_bits);
              max_nonconst_d =
                std::max(max_nonconst_d, best_cells[idx].prefix_bits);
            }
          }
        }

        reported_depth = max_nonconst_d;
        const unsigned deep_threshold =
          exp_end + static_cast<unsigned>(spec.f / 2);
        is_fine = (nonconst_count > 0 && max_nonconst_d >= exp_end);
        is_full_depth =
          (nonconst_count > 0 && max_nonconst_d >= width &&
           (nonconst_count == 1 || min_nonconst_d >= exp_end));
        is_deep =
          (nonconst_count >= 2 && max_nonconst_d >= deep_threshold &&
           min_nonconst_d >= exp_end);
      }

      const unsigned deep_cap = use_ladder ? 8u : 10u;
      const unsigned effective_fine_cap = compute_effective_max_splits(
        config_.max_dyadic_splits,
        config_.max_dyadic_splits_explicit,
        a.expr.id(),
        width,
        true);
      const bool should_fallback =
        !found || (a.dyadic_splits >= config_.max_dyadic_splits) ||
        (is_fine && a.fine_splits >= effective_fine_cap) ||
        (is_full_depth && a.full_depth_splits >= 4) ||
        (is_deep && a.deep_splits >= deep_cap);

      if(should_fallback)
      {
        emit_full_float_circuit();
        a.fell_back_to_circuit = true;
        progress = true;
        log.status() << "Found spurious '" << a.as_string()
                     << "' (float dyadic fallback to circuit after "
                     << a.dyadic_splits << " splits)" << messaget::eom;
        return;
      }

      float_utilst float_utils(prop);
      float_utils.spec = spec;

      const auto emit_float_lemma =
        [&](
          const std::vector<float_dyadic_cellt> &cells,
          const float_boundt &bound,
          const dyadic_cell_keyt &key)
      {
        bvt cond_lits;
        cond_lits.reserve(a.no_operands + (rm_is_const ? 0 : 1));
        for(std::size_t idx = 0; idx < a.no_operands; ++idx)
        {
          cond_lits.push_back(encode_float_dyadic_cell(
            prop, float_utils, a.operand_bv(idx), cells[idx], vals[idx]));
        }
        if(!rm_is_const)
        {
          cond_lits.push_back(bv_utils.equal(
            a.rm_bv, bv_utils.build_constant(a.rm_value, a.rm_bv.size())));
        }

        const literalt in_cell = prop.land(cond_lits);
        literalt rhs;
        switch(bound.kind)
        {
        case float_boundt::kindt::EXACT_NAN:
          rhs = bv_utils.equal(
            a.result_bv,
            float_utils.build_constant(ieee_float_valuet::NaN(spec)));
          break;
        case float_boundt::kindt::EXACT_BITS:
          rhs =
            bv_utils.equal(a.result_bv, float_utils.build_constant(bound.lo));
          break;
        case float_boundt::kindt::INTERVAL:
          rhs = prop.land(
            float_utils.relation(
              float_utils.build_constant(bound.lo),
              float_utilst::relt::LE,
              a.result_bv),
            float_utils.relation(
              a.result_bv,
              float_utilst::relt::LE,
              float_utils.build_constant(bound.hi)));
          break;
        }

        prop.l_set_to_true(
          prop.limplies(prop.land(a.cell_active_lit, in_cell), rhs));
        a.emitted_cells.insert(key);
        approximationt::emitted_boxt box;
        box.is_float = true;
        box.has_rm = !rm_is_const;
        box.rm = a.rm_value;
        box.n = a.no_operands;
        for(std::size_t idx = 0; idx < a.no_operands; ++idx)
          box.float_cells[idx] = cells[idx];
        a.emitted_boxes.push_back(box);
        a.dyadic_splits++;
      };

      if(use_ladder)
      {
        bool any_above_zero = false;
        for(std::size_t idx = 0; idx < a.no_operands; ++idx)
        {
          if(!is_const[idx] && best_levels[idx] > 0u)
          {
            any_above_zero = true;
            break;
          }
        }
        if(any_above_zero)
        {
          auto [lvl0_cells, lvl0_key] =
            build_ladder_cells_and_key({0u, 0u, 0u});
          if(a.emitted_cells.count(lvl0_key) == 0)
          {
            const float_boundt lvl0_bound =
              compute_float_op_bounds(a.expr.id(), lvl0_cells, rounding_mode);
            emit_float_lemma(lvl0_cells, lvl0_bound, lvl0_key);
          }
        }
      }

      emit_float_lemma(best_cells, best_bound, best_key);
      if(is_fine)
        a.fine_splits++;
      if(is_full_depth)
        a.full_depth_splits++;
      if(is_deep)
        a.deep_splits++;
      a.max_depth_reached = std::max(a.max_depth_reached, reported_depth);
      if(a.over_state < MAX_STATE - 1)
        a.over_state++;
      progress = true;
      log.status() << "Found spurious '" << a.as_string()
                   << "' (float dyadic depth " << reported_depth << ", splits "
                   << a.dyadic_splits << ")" << messaget::eom;
      return;
    }

    const auto &float_op = to_ieee_float_op_expr(a.expr);

    // Get the rounding mode of the model. Without simplification, get() may
    // return an expression rather than a constant: then the rounding mode is
    // treated as unknown, which leads to the exact circuit below.
    const exprt rounding_mode_expr =
      simplify_expr(get(float_op.rounding_mode()), ns);
    const auto rounding_mode_value =
      rounding_mode_expr.is_constant()
        ? numeric_cast<mp_integer>(to_constant_expr(rounding_mode_expr))
        : std::optional<mp_integer>{};
    const std::size_t rounding_mode_int =
      rounding_mode_value.has_value() && *rounding_mode_value >= 0 &&
          *rounding_mode_value <= ieee_floatt::ROUND_TO_AWAY
        ? numeric_cast_v<std::size_t>(*rounding_mode_value)
        : ieee_floatt::ROUND_TO_AWAY + 1;

    // The rounding mode is an arbitrary integer, which may be outside the
    // range of valid rounding modes in the current model. Such a model can
    // only be ruled out using the exact circuit.
    const bool valid_rounding_mode =
      rounding_mode_int <= ieee_floatt::ROUND_TO_AWAY;
    const ieee_floatt::rounding_modet rounding_mode =
      valid_rounding_mode ? (ieee_floatt::rounding_modet)rounding_mode_int
                          : ieee_floatt::ROUND_TO_EVEN;

    ieee_floatt o0(spec, rounding_mode), o1(spec, rounding_mode);

    o0.unpack(a.op0_value);
    o1.unpack(a.op1_value);

    ieee_floatt result = o0;

    if(valid_rounding_mode)
    {
      if(a.expr.id() == ID_floatbv_plus)
        result += o1;
      else if(a.expr.id() == ID_floatbv_minus)
        result -= o1;
      else if(a.expr.id() == ID_floatbv_mult)
        result *= o1;
      else if(a.expr.id() == ID_floatbv_div)
        result /= o1;
      else
        UNREACHABLE;

      if(result.pack() == a.result_value) // ok
        return;
    }

#ifdef DEBUG
    ieee_floatt rr(spec);
    rr.unpack(a.result_value);

    log.debug() << "S1: " << o0 << " " << a.expr.id() << " " << o1
                << " != " << rr << messaget::eom;
    log.debug() << "S2: " << integer2binary(a.op0_value, spec.width()) << " "
                << a.expr.id() << " "
                << integer2binary(a.op1_value, spec.width())
                << "!=" << integer2binary(a.result_value, spec.width())
                << messaget::eom;
    log.debug() << "S3: " << integer2binary(a.op0_value, spec.width()) << " "
                << a.expr.id() << " "
                << integer2binary(a.op1_value, spec.width())
                << "==" << integer2binary(result.pack(), spec.width())
                << messaget::eom;
#endif

    if(valid_rounding_mode && a.over_state < config_.max_node_refinement)
    {
      float_utilst float_utils(prop);
      float_utils.spec=spec;

      // the point lemma only holds for this particular rounding mode
      literalt rounding_mode_equal = bv_utils.equal(
        a.rm_bv, bv_utils.build_constant(rounding_mode_int, a.rm_bv.size()));

      literalt op0_equal =
        bv_utils.equal(a.op0_bv, float_utils.build_constant(o0));

      literalt op1_equal =
        bv_utils.equal(a.op1_bv, float_utils.build_constant(o1));

      literalt result_equal =
        bv_utils.equal(a.result_bv, float_utils.build_constant(result));

      literalt op0_and_op1_equal = prop.land(op0_equal, op1_equal);

      prop.l_set_to_true(prop.limplies(
        prop.land(rounding_mode_equal, op0_and_op1_equal), result_equal));
    }
    else
    {
      // give up
      // remove any previous over-approximation
      a.over_assumptions.clear();
      a.over_state = MAX_STATE;

      bvt r;
      float_utilst float_utils(prop);
      float_utils.spec=spec;

      // use the rounding mode operand, not the rounding mode of this model
      float_utils.set_rounding_mode(a.rm_bv);

      bvt op0 = a.op0_bv, op1 = a.op1_bv, res = a.result_bv;

      if(a.expr.id() == ID_floatbv_plus)
        r = float_utils.add(op0, op1);
      else if(a.expr.id() == ID_floatbv_minus)
        r = float_utils.sub(op0, op1);
      else if(a.expr.id() == ID_floatbv_mult)
        r = float_utils.mul(op0, op1);
      else if(a.expr.id() == ID_floatbv_div)
        r = float_utils.div(op0, op1);
      else
        UNREACHABLE;

      CHECK_RETURN(r.size() == res.size());
      bv_utils.set_equal(r, res);
    }
  }
  else if(type.id() == ID_signedbv || type.id() == ID_unsignedbv)
  {
    // these are all binary
    INVARIANT(
      a.expr.operands().size() == 2, "all (un)signedbv typed exprs are binary");

    // already full interpretation?
    // (--refine-int-point: only once the full circuit has been added)
    if(
      a.over_state == MAX_STATE ||
      (!config_.refine_dyadic && !config_.refine_int_point &&
       a.over_state > 0))
    {
      return;
    }

    bv_spect spec(type);

    const auto emit_full_int_circuit = [&]()
    {
      if(config_.refine_dyadic)
      {
        a.over_assumptions.clear();
        if(!a.cell_active_lit.is_constant())
          prop.l_set_to_true(!a.cell_active_lit);
      }

      bvt r;
      const bv_utilst::representationt rep =
        type.id() == ID_signedbv ? bv_utilst::representationt::SIGNED
                                 : bv_utilst::representationt::UNSIGNED;
      if(a.expr.id() == ID_mult)
        r = bv_utils.multiplier(a.op0_bv, a.op1_bv, rep);
      else if(a.expr.id() == ID_div)
        r = bv_utils.divider(a.op0_bv, a.op1_bv, rep);
      else if(a.expr.id() == ID_mod)
        r = bv_utils.remainder(a.op0_bv, a.op1_bv, rep);
      else
        UNREACHABLE;

      bv_utils.set_equal(r, a.result_bv);
    };

    if(config_.refine_dyadic)
    {
      const std::size_t width = spec.width;
      const bool is_signed = spec.is_signed;

      // division by zero is never spurious
      if((a.expr.id() == ID_div || a.expr.id() == ID_mod) && a.op1_value == 0)
        return;

      const mp_integer exact_raw = eval_int_exact_raw(
        a.expr.id(), a.op0_value, a.op1_value, width, is_signed);
      if(exact_raw == a.result_value)
        return;

      // --dyadic-lsb-cells: if the witness disagrees in the low bits, refine
      // with an exact LSB slice instead of an MSB cell (dyadic_lsb.cpp).
      if(const std::size_t k = lsb_refinement_width(a, exact_raw, width); k)
      {
        if(k < width)
        {
          emit_lsb_lemma(a, k);
          return;
        }
        // k == width: the slice is the exact multiplier
        emit_full_int_circuit();
        a.over_state = MAX_STATE;
        a.fell_back_to_circuit = true;
        a.lsb_exact = true;
        a.lsb_k = width;
        a.lsb_lemmas++;
        progress = true;
        log.status() << "Found spurious '" << a.as_string()
                     << "' (dyadic LSB slice k=" << k
                     << " is the exact circuit)" << messaget::eom;
        return;
      }

      const bv_utilst::representationt rep =
        is_signed ? bv_utilst::representationt::SIGNED
                  : bv_utilst::representationt::UNSIGNED;

      const mp_integer res_val =
        unpack_int_value(a.result_value, width, is_signed);

      const std::array<bool, 2> is_const = {
        bv_utilst::is_constant(a.op0_bv), bv_utilst::is_constant(a.op1_bv)};
      const unsigned uwidth = static_cast<unsigned>(width);
      const unsigned d_init =
        std::clamp(config_.dyadic_initial_bits.value_or(3u), 1u, uwidth);
      const unsigned min_d =
        config_.dyadic_initial_bits.has_value() ? d_init : 1u;

      const auto build_cells_and_key =
        [&](const std::array<unsigned, 2> &depths)
        -> std::pair<std::array<int_dyadic_cellt, 2>, dyadic_cell_keyt>
      {
        const unsigned eff_d0 = is_const[0] ? uwidth : depths[0];
        const unsigned eff_d1 = is_const[1] ? uwidth : depths[1];
        const int_dyadic_cellt c0 =
          make_int_dyadic_cell(a.op0_value, width, is_signed, eff_d0);
        const int_dyadic_cellt c1 =
          make_int_dyadic_cell(a.op1_value, width, is_signed, eff_d1);
        dyadic_cell_keyt key{
          {c0.depth, c1.depth, 0u},
          mp_integer(0),
          {0u, 0u, 0u},
          {c0.prefix, c1.prefix, 0}};
        return {{c0, c1}, std::move(key)};
      };

      bool found = false;
      std::array<unsigned, 2> best_depths = {d_init, d_init};
      std::array<int_dyadic_cellt, 2> best_cells;
      dyadic_cell_keyt best_key;
      int_boundt best_bound;

      unsigned depth = d_init;
      while(true)
      {
        const std::array<unsigned, 2> depths = {depth, depth};
        auto [cells, key] = build_cells_and_key(depths);
        if(a.emitted_cells.count(key) == 0)
        {
          const int_boundt bound =
            compute_int_op_bounds(a.expr.id(), cells[0], cells[1]);

          if(
            bound.kind != int_boundt::kindt::EMPTY_OR_FULL &&
            !bound.contains(res_val))
          {
            found = true;
            best_depths = depths;
            best_cells = cells;
            best_key = std::move(key);
            best_bound = bound;
            break;
          }
        }

        if(depth >= uwidth)
          break;
        depth = std::min(uwidth, depth + config_.dyadic_step_bits);
      }

      if(found)
      {
        for(std::size_t step_i = 0; step_i < 2; ++step_i)
        {
          const std::size_t idx = (a.dyadic_splits + step_i) % 2;
          if(is_const[idx] || best_depths[idx] <= min_d)
            continue;

          unsigned lo = min_d;
          unsigned hi = best_depths[idx];
          while(lo < hi)
          {
            const unsigned mid = lo + (hi - lo) / 2;
            std::array<unsigned, 2> cand_depths = best_depths;
            cand_depths[idx] = mid;
            auto [cand_cells, cand_key] = build_cells_and_key(cand_depths);
            if(a.emitted_cells.count(cand_key) == 0)
            {
              const int_boundt cand_bound = compute_int_op_bounds(
                a.expr.id(), cand_cells[0], cand_cells[1]);
              if(
                cand_bound.kind != int_boundt::kindt::EMPTY_OR_FULL &&
                !cand_bound.contains(res_val))
              {
                best_depths = cand_depths;
                best_cells = cand_cells;
                best_key = std::move(cand_key);
                best_bound = cand_bound;
                hi = mid;
                continue;
              }
            }
            lo = mid + 1;
          }
        }
      }

      unsigned nonconst_count = 0;
      unsigned min_nonconst_d = uwidth;
      unsigned max_nonconst_d = 0;
      if(found)
      {
        for(std::size_t idx = 0; idx < 2; ++idx)
        {
          if(!is_const[idx])
          {
            nonconst_count++;
            min_nonconst_d = std::min(min_nonconst_d, best_cells[idx].depth);
            max_nonconst_d = std::max(max_nonconst_d, best_cells[idx].depth);
          }
        }
      }

      const unsigned deep_threshold = static_cast<unsigned>((3 * width) / 4);
      const bool is_full_depth =
        (nonconst_count > 0 && max_nonconst_d >= uwidth &&
         (nonconst_count == 1 || min_nonconst_d >= uwidth / 2));
      const bool is_deep =
        (nonconst_count >= 2 && max_nonconst_d >= deep_threshold &&
         min_nonconst_d >= uwidth / 2);

      const unsigned effective_max_splits = compute_effective_max_splits(
        config_.max_dyadic_splits,
        config_.max_dyadic_splits_explicit,
        a.expr.id(),
        width,
        false);
      const bool should_fallback =
        !found || (a.dyadic_splits >= effective_max_splits) ||
        (is_full_depth && a.full_depth_splits >= 4) ||
        (is_deep && a.deep_splits >= 10);

      if(should_fallback)
      {
        emit_full_int_circuit();
        a.over_state = MAX_STATE;
        a.fell_back_to_circuit = true;
        progress = true;
        log.status() << "Found spurious '" << a.as_string()
                     << "' (dyadic fallback to circuit after "
                     << a.dyadic_splits << " splits)" << messaget::eom;
        return;
      }

      const literalt in_box = prop.land(
        encode_int_dyadic_cell(
          prop, a.op0_bv, a.op0_value, best_cells[0].depth),
        encode_int_dyadic_cell(
          prop, a.op1_bv, a.op1_value, best_cells[1].depth));

      literalt rhs;
      if(
        best_bound.kind == int_boundt::kindt::SINGLE_INTERVAL &&
        best_bound.lo == best_bound.hi)
      {
        rhs = bv_utils.equal(
          a.result_bv, bv_utils.build_constant(best_bound.lo, width));
      }
      else if(best_bound.kind == int_boundt::kindt::SINGLE_INTERVAL)
      {
        rhs = prop.land(
          bv_utils.rel(
            bv_utils.build_constant(best_bound.lo, width),
            ID_le,
            a.result_bv,
            rep),
          bv_utils.rel(
            a.result_bv,
            ID_le,
            bv_utils.build_constant(best_bound.hi, width),
            rep));
      }
      else
      {
        rhs = prop.lor(
          bv_utils.rel(
            bv_utils.build_constant(best_bound.lo, width),
            ID_le,
            a.result_bv,
            rep),
          bv_utils.rel(
            a.result_bv,
            ID_le,
            bv_utils.build_constant(best_bound.hi, width),
            rep));
      }

      prop.l_set_to_true(
        prop.limplies(prop.land(a.cell_active_lit, in_box), rhs));
      a.emitted_cells.insert(best_key);
      {
        approximationt::emitted_boxt box;
        box.is_float = false;
        box.n = 2;
        box.int_cells[0] = best_cells[0];
        box.int_cells[1] = best_cells[1];
        a.emitted_boxes.push_back(box);
      }
      a.dyadic_splits++;
      if(is_full_depth)
        a.full_depth_splits++;
      if(is_deep)
        a.deep_splits++;
      a.max_depth_reached = std::max(a.max_depth_reached, max_nonconst_d);
      if(a.over_state < MAX_STATE - 1)
        a.over_state++;
      progress = true;
      log.status() << "Found spurious '" << a.as_string() << "' (dyadic depth "
                   << max_nonconst_d << ", splits " << a.dyadic_splits << ")"
                   << messaget::eom;
      return;
    }

    bv_arithmetict o0(spec), o1(spec);
    o0.unpack(a.op0_value);
    o1.unpack(a.op1_value);
    const mp_integer op0_pattern = o0.pack();
    const mp_integer op1_pattern = o1.pack();

    // division by zero is never spurious

    if((a.expr.id() == ID_div || a.expr.id() == ID_mod) && o1 == 0)
      return;

    if(a.expr.id() == ID_mult)
      o0 *= o1;
    else if(a.expr.id() == ID_div)
      o0 /= o1;
    else if(a.expr.id() == ID_mod)
      o0 %= o1;
    else
      UNREACHABLE;

    if(o0.pack() == a.result_value) // ok
      return;

    if(config_.refine_int_point && a.over_state < config_.max_node_refinement)
    {
      // first only exclude this point,
      // (op0 == c0 && op1 == c1) => result == exact value,
      // which needs no multiplier or divider gates
      const std::size_t width = a.result_bv.size();
      literalt op0_equal =
        bv_utils.equal(a.op0_bv, bv_utilst::build_constant(op0_pattern, width));
      literalt op1_equal =
        bv_utils.equal(a.op1_bv, bv_utilst::build_constant(op1_pattern, width));
      literalt result_equal = bv_utils.equal(
        a.result_bv, bv_utilst::build_constant(o0.pack(), width));

      prop.l_set_to_true(
        prop.limplies(prop.land(op0_equal, op1_equal), result_equal));
    }
    else if(config_.refine_int_point || a.over_state == 0)
    {
      // we give up and add the full interpretation
      // (--refine-int-point: after max_node_refinement point lemmas)
      if(config_.refine_int_point)
        a.over_state = MAX_STATE;

      emit_full_int_circuit();
    }
    else
      UNREACHABLE;
  }
  else if(type.id() == ID_fixedbv)
  {
    // TODO: not implemented
    TODO;
  }
  else
  {
    UNREACHABLE;
  }

  log.status() << "Found spurious '" << a.as_string() << "' (state "
               << a.over_state << ")" << messaget::eom;

  progress = true;
  if(a.over_state < MAX_STATE)
    a.over_state++;
}

/// inspect if proof holds on original formula, otherwise refine
/// underapproximation
void bv_refinementt::check_UNSAT(approximationt &a)
{
  // part of the conflict?
  if(!this->conflicts_with(a))
    return;

  log.status() << "Found assumption for '" << a.as_string()
               << "' in proof (state " << a.under_state << ")" << messaget::eom;

  PRECONDITION(!a.under_assumptions.empty());

  a.under_assumptions.clear();

  if(a.expr.type().id() == ID_floatbv)
  {
    const floatbv_typet &floatbv_type = to_floatbv_type(a.expr.type());
    ieee_float_spect spec(floatbv_type);

    float_utilst float_utils(prop);
    float_utils.spec = spec;

    if(config_.refine_dyadic)
    {
      const auto has_conflict = [&](const std::vector<exprt> &assumptions)
      {
        for(const exprt &e : assumptions)
        {
          if(prop.is_in_conflict(to_literal_expr(e).get_literal()))
            return true;
        }
        return false;
      };

      for(std::size_t idx = 0; idx < a.no_operands; ++idx)
      {
        if(!has_conflict(a.operand_under_assumptions[idx]))
          continue;

        const bvt fraction = float_utils.get_fraction(a.operand_bv(idx));
        const std::size_t prev_size = a.operand_under_assumptions[idx].size();

        while(true)
        {
          std::vector<exprt> next_assumptions;
          if(!a.operand_under_sign_exp_free[idx])
          {
            a.operand_under_sign_exp_free[idx] = true;
            next_assumptions.reserve(fraction.size());
            for(std::size_t i = 0; i < fraction.size(); ++i)
            {
              if(!fraction[i].is_constant())
                next_assumptions.push_back(literal_exprt(!fraction[i]));
            }
          }
          else
          {
            a.operand_under_free_bits[idx] = std::min(
              static_cast<unsigned>(spec.f),
              a.operand_under_free_bits[idx] + config_.dyadic_step_bits);
            if(a.operand_under_free_bits[idx] < spec.f)
            {
              const std::size_t keep_count =
                spec.f - a.operand_under_free_bits[idx];
              next_assumptions.reserve(keep_count);
              for(std::size_t i = 0; i < keep_count; ++i)
              {
                if(!fraction[i].is_constant())
                  next_assumptions.push_back(literal_exprt(!fraction[i]));
              }
            }
          }

          a.operand_under_assumptions[idx] = std::move(next_assumptions);
          if(
            a.operand_under_assumptions[idx].size() < prev_size ||
            (a.operand_under_sign_exp_free[idx] &&
             a.operand_under_free_bits[idx] >= spec.f))
          {
            break;
          }
        }
      }

      for(std::size_t idx = 0; idx < a.no_operands; ++idx)
      {
        a.under_assumptions.insert(
          a.under_assumptions.end(),
          a.operand_under_assumptions[idx].begin(),
          a.operand_under_assumptions[idx].end());
      }
    }
    else
    {
      a.under_assumptions.reserve(a.op0_bv.size() + a.op1_bv.size());

      // the fraction without hidden bit
      const bvt fraction0 = float_utils.get_fraction(a.op0_bv);
      const bvt fraction1 = float_utils.get_fraction(a.op1_bv);

      if(a.under_state == 0)
      {
        // we first set sign and exponent free,
        // but keep the fraction zero

        for(std::size_t i = 0; i < fraction0.size(); i++)
          a.add_under_assumption(!fraction0[i]);

        for(std::size_t i = 0; i < fraction1.size(); i++)
          a.add_under_assumption(!fraction1[i]);
      }
      else
      {
        // now fraction: make this grow quadratically
        unsigned x = a.under_state * a.under_state;

        if(x >= MAX_FLOAT_UNDERAPPROX && x >= a.result_bv.size())
        {
          // make it free altogether, this guarantees progress
        }
        else
        {
          // set x bits of both exponent and mantissa free
          // need to start with most-significant bits

#if 0
          for(std::size_t i=x; i<fraction0.size(); i++)
            a.add_under_assumption(!fraction0[fraction0.size()-i-1]);

          for(std::size_t i=x; i<fraction1.size(); i++)
            a.add_under_assumption(!fraction1[fraction1.size()-i-1]);
#endif
        }
      }
    }
  }
  else if(config_.refine_dyadic)
  {
    const auto has_conflict = [&](const std::vector<exprt> &assumptions)
    {
      for(const exprt &e : assumptions)
      {
        if(prop.is_in_conflict(to_literal_expr(e).get_literal()))
          return true;
      }
      return false;
    };

    for(std::size_t k = 0; k < a.no_operands; ++k)
    {
      if(!has_conflict(a.operand_under_assumptions[k]))
        continue;

      const bvt &op_bv = a.operand_bv(k);
      const std::size_t prev_size = a.operand_under_assumptions[k].size();

      while(true)
      {
        a.operand_under_free_bits[k] += config_.dyadic_step_bits;
        std::vector<exprt> next_assumptions;
        if(a.operand_under_free_bits[k] < op_bv.size())
        {
          next_assumptions.reserve(op_bv.size() - a.operand_under_free_bits[k]);
          for(std::size_t i = a.operand_under_free_bits[k]; i < op_bv.size();
              ++i)
          {
            if(!op_bv[i].is_constant())
              next_assumptions.push_back(literal_exprt(!op_bv[i]));
          }
        }

        a.operand_under_assumptions[k] = std::move(next_assumptions);
        if(
          a.operand_under_assumptions[k].size() < prev_size ||
          a.operand_under_free_bits[k] >= op_bv.size())
        {
          break;
        }
      }
    }

    for(std::size_t k = 0; k < a.no_operands; ++k)
    {
      a.under_assumptions.insert(
        a.under_assumptions.end(),
        a.operand_under_assumptions[k].begin(),
        a.operand_under_assumptions[k].end());
    }
  }
  else
  {
    unsigned x = a.under_state + 1;

    if(x >= MAX_INTEGER_UNDERAPPROX && x >= a.result_bv.size())
    {
      // make it free altogether, this guarantees progress
    }
    else
    {
      // set x least-significant bits free
      a.under_assumptions.reserve(a.op0_bv.size() + a.op1_bv.size());

      for(std::size_t i = x; i < a.op0_bv.size(); i++)
        a.add_under_assumption(!a.op0_bv[i]);

      for(std::size_t i = x; i < a.op1_bv.size(); i++)
        a.add_under_assumption(!a.op1_bv[i]);
    }
  }

  a.under_state++;
  progress = true;
}

/// check if an under-approximation is part of the conflict
bool bv_refinementt::conflicts_with(approximationt &a)
{
  for(std::size_t i = 0; i < a.under_assumptions.size(); i++)
  {
    if(prop.is_in_conflict(
         to_literal_expr(a.under_assumptions[i]).get_literal()))
    {
      return true;
    }
  }

  return false;
}

/// --dyadic-class-lemmas: assert the exact IEEE class/sign lemmas of an
/// abstracted floatbv plus/minus/mult/div (float_class_lemmas.h). They are
/// implied by the exact circuit, so they hold in every later refinement.
void bv_refinementt::add_class_lemmas(const approximationt &a)
{
  const irep_idt &id = a.expr.id();
  if(
    a.expr.type().id() != ID_floatbv ||
    (id != ID_floatbv_plus && id != ID_floatbv_minus && id != ID_floatbv_mult &&
     id != ID_floatbv_div))
  {
    return;
  }

  const cnft *cnf = dynamic_cast<const cnft *>(&prop);
  const std::size_t clauses_before = cnf ? cnf->no_clauses() : 0;
  const std::vector<literalt> lemmas = float_class_lemmas(
    prop,
    ieee_float_spect(to_floatbv_type(a.expr.type())),
    id,
    a.op0_bv,
    a.op1_bv,
    a.rm_bv,
    a.result_bv);
  for(const literalt &l : lemmas)
    prop.l_set_to_true(l);
  class_lemma_ops++;
  // without a CNF backend, count one clause per lemma
  class_lemma_clauses +=
    cnf ? cnf->no_clauses() - clauses_before : lemmas.size();
}

void bv_refinementt::initialize(approximationt &a)
{
  a.over_state = a.under_state = 0;

  if(config_.refine_dyadic)
  {
    if(!config_.dyadic_underapprox)
      return;

    for(std::size_t k = 0; k < a.no_operands; ++k)
    {
      const bvt &op_bv = a.operand_bv(k);
      a.operand_under_assumptions[k].clear();
      a.operand_under_assumptions[k].reserve(op_bv.size());
      for(std::size_t i = 0; i < op_bv.size(); ++i)
      {
        if(!op_bv[i].is_constant())
          a.operand_under_assumptions[k].push_back(literal_exprt(!op_bv[i]));
      }
      a.under_assumptions.insert(
        a.under_assumptions.end(),
        a.operand_under_assumptions[k].begin(),
        a.operand_under_assumptions[k].end());
    }
    return;
  }

  a.under_assumptions.reserve(a.op0_bv.size() + a.op1_bv.size());

  // initially, we force the operands to be all zero

  for(std::size_t i = 0; i < a.op0_bv.size(); i++)
    a.add_under_assumption(!a.op0_bv[i]);

  for(std::size_t i = 0; i < a.op1_bv.size(); i++)
    a.add_under_assumption(!a.op1_bv[i]);
}

/// Whether \p bv is the constant 0, ..., 4, i.e. a valid rounding mode.
static bool is_valid_constant_rounding_mode(const bvt &bv)
{
  if(!bv_utilst::is_constant(bv))
    return false;

  mp_integer value = 0;
  for(std::size_t i = 0; i < bv.size(); ++i)
    if(bv[i].is_true())
      value += power(2, i);

  return value <= ieee_floatt::ROUND_TO_AWAY;
}

/// Whether the approximations of \p expr and of another expression of the same
/// operator and type, with operands that have the same literals, can share one
/// result. This holds if the operator is a function of its operands. It is not
/// if the circuit has unconstrained bits: floating-point operations whose
/// rounding mode is not one of the five valid constants (the exact circuits
/// return a fresh bit per circuit), and the integer / and % with a divisor
/// that may be zero.
bool bv_refinementt::shares_result(const exprt &expr)
{
  const irep_idt &id = expr.id();

  if(expr.operands().size() == 3)
  {
    // floating-point operation: the third operand is the rounding mode
    return is_valid_constant_rounding_mode(convert_bv(expr.operands()[2]));
  }

  if(id == ID_div || id == ID_mod)
  {
    for(const literalt &l : convert_bv(expr.operands()[1]))
      if(l.is_true())
        return true;
    return false;
  }

  return true;
}

void bv_refinementt::record_bv_dep_group(const bvt &bv, std::size_t group_id)
{
  for(const literalt &lit : bv)
  {
    if(!lit.is_constant())
      var_to_dep_group.emplace(lit.var_no(), group_id);
  }
}

std::size_t
bv_refinementt::get_or_create_dep_group(const std::vector<std::size_t> &ids)
{
  constexpr std::size_t invalid_group = std::numeric_limits<std::size_t>::max();
  if(ids.size() == 1)
  {
    const std::size_t id = ids[0];
    if(
      id < singleton_dep_group.size() &&
      singleton_dep_group[id] != invalid_group)
    {
      return singleton_dep_group[id];
    }
    if(id >= singleton_dep_group.size())
      singleton_dep_group.resize(id + 1, invalid_group);
    dep_groups.push_back(ids);
    const std::size_t gid = dep_groups.size() - 1;
    singleton_dep_group[id] = gid;
    return gid;
  }
  dep_groups.push_back(ids);
  return dep_groups.size() - 1;
}

const bvt &bv_refinementt::convert_bv(
  const exprt &expr,
  std::optional<std::size_t> expected_width)
{
  if(!config_.refine_dyadic)
    return SUB::convert_bv(expr, expected_width);

  struct depth_guardt
  {
    unsigned &depth;
    std::vector<std::size_t> &trail;
    depth_guardt(unsigned &d, std::vector<std::size_t> &t) : depth(d), trail(t)
    {
      ++depth;
    }
    ~depth_guardt()
    {
      --depth;
      if(depth == 0)
        trail.clear();
    }
  } guard(convert_bv_depth, dep_trail);

  const std::size_t frame_start = dep_trail.size();
  const bvt &res = SUB::convert_bv(expr, expected_width);

  if(dep_trail.size() == frame_start)
  {
    std::size_t last_group = std::numeric_limits<std::size_t>::max();
    for(const literalt &lit : res)
    {
      if(lit.is_constant())
        continue;
      const auto it = var_to_dep_group.find(lit.var_no());
      if(it != var_to_dep_group.end() && it->second != last_group)
      {
        last_group = it->second;
        const auto &grp = dep_groups[last_group];
        dep_trail.insert(dep_trail.end(), grp.begin(), grp.end());
      }
    }
  }
  else
  {
    std::sort(dep_trail.begin() + frame_start, dep_trail.end());
    dep_trail.erase(
      std::unique(dep_trail.begin() + frame_start, dep_trail.end()),
      dep_trail.end());

    bool has_unmapped = false;
    for(const literalt &lit : res)
    {
      if(!lit.is_constant() && var_to_dep_group.count(lit.var_no()) == 0)
      {
        has_unmapped = true;
        break;
      }
    }

    if(has_unmapped)
    {
      std::vector<std::size_t> deps(
        dep_trail.begin() + frame_start, dep_trail.end());
      const std::size_t group_id = get_or_create_dep_group(deps);
      record_bv_dep_group(res, group_id);
    }
  }

  return res;
}

bv_refinementt::approximationt &
bv_refinementt::add_approximation(const exprt &expr, bvt &bv)
{
  // the dyadic refinement has its own structural sharing
  if(
    config_.refine_dyadic || !config_.refine_congruence ||
    !shares_result(expr))
  {
    return new_approximation(expr, bv);
  }

  // The approximated operators are functions of their operands (for
  // floating-point operations the rounding mode is the third operand), so
  // approximations with the same operand literals can share one result.
  // Converting the operands here is cached by boolbvt, so new_approximation
  // gets the same literals.
  approximation_keyt key;
  key.id = expr.id();
  key.type = expr.type();
  for(const auto &op : expr.operands())
  {
    std::vector<unsigned> lits;
    for(const literalt &l : convert_bv(op))
      lits.push_back(l.get());
    key.operands.push_back(std::move(lits));
  }

  // the operands of commutative operators are sorted; the rounding mode of
  // floating-point operations stays in its place
  const bool commutative = expr.id() == ID_mult ||
                           expr.id() == ID_floatbv_plus ||
                           expr.id() == ID_floatbv_mult;
  if(
    commutative && key.operands.size() >= 2 &&
    key.operands[1] < key.operands[0])
  {
    std::swap(key.operands[0], key.operands[1]);
  }

  const auto hit = approximation_cache.find(key);
  if(hit != approximation_cache.end())
  {
    ++congruence_sharing_hits;
    bv = hit->second->result_bv;
    return *hit->second;
  }

  approximationt &a = new_approximation(expr, bv);
  approximation_cache.emplace(std::move(key), &a);
  return a;
}

bv_refinementt::approximationt &
bv_refinementt::new_approximation(const exprt &expr, bvt &bv)
{
  std::size_t width = boolbv_width(expr.type());
  PRECONDITION(width != 0);

  if(config_.refine_dyadic)
  {
    const std::size_t op_frame = dep_trail.size();

    std::size_t no_operands = 0;
    bvt op0_bv, op1_bv, op2_bv, rm_bv;
    if(expr.id() == ID_floatbv_fma)
    {
      const auto &fma_expr = to_floatbv_fma_expr(expr);
      no_operands = 3;
      op0_bv = convert_bv(fma_expr.op_multiply_lhs());
      op1_bv = convert_bv(fma_expr.op_multiply_rhs());
      op2_bv = convert_bv(fma_expr.op_add());
      rm_bv = convert_bv(fma_expr.rounding_mode());
    }
    else if(can_cast_expr<ieee_float_op_exprt>(expr))
    {
      const auto &float_op = to_ieee_float_op_expr(expr);
      no_operands = 2;
      op0_bv = convert_bv(float_op.lhs());
      op1_bv = convert_bv(float_op.rhs());
      rm_bv = convert_bv(float_op.rounding_mode());
    }
    else if(expr.id() == ID_function_application)
    {
      const auto &app = to_function_application_expr(expr);
      if(app.arguments().size() == 1)
      {
        no_operands = 1;
        op0_bv = convert_bv(app.arguments()[0]);
      }
      else if(app.arguments().size() == 2)
      {
        no_operands = 2;
        op0_bv = convert_bv(app.arguments()[0]);
        op1_bv = convert_bv(app.arguments()[1]);
      }
      else
        UNREACHABLE;
    }
    else
    {
      no_operands = expr.operands().size();
      if(no_operands == 1)
        op0_bv = convert_bv(to_unary_expr(expr).op());
      else if(no_operands == 2)
      {
        op0_bv = convert_bv(to_binary_expr(expr).op0());
        op1_bv = convert_bv(to_binary_expr(expr).op1());
      }
      else
        UNREACHABLE;
    }

    // The exact circuits of floating-point operations are not functions of
    // their operands if the rounding mode is not one of the five valid
    // constants (they return a fresh bit), and the exact integer divider
    // leaves quotient and remainder unconstrained when the divisor is zero.
    // Such operations do not share a result (as in shares_result()).
    const bool share_result =
      config_.dyadic_congruence &&
      (rm_bv.empty() || is_valid_constant_rounding_mode(rm_bv)) &&
      ((expr.id() != ID_div && expr.id() != ID_mod) || shares_result(expr));

    approx_cache_keyt cache_key;
    if(share_result)
    {
      const auto to_lit_vec = [](const bvt &lits)
      {
        std::vector<unsigned> out;
        out.reserve(lits.size());
        for(const literalt &l : lits)
          out.push_back(l.get());
        return out;
      };

      if(expr.id() == ID_function_application)
      {
        const exprt &fn = to_function_application_expr(expr).function();
        cache_key.op_tag = is_ssa_expr(fn)
                             ? to_ssa_expr(fn).get_original_name()
                             : to_symbol_expr(fn).get_identifier();
      }
      else
      {
        cache_key.op_tag = expr.id();
      }
      cache_key.type_id = expr.type().id();
      cache_key.width = width;
      cache_key.rm_lits = to_lit_vec(rm_bv);
      cache_key.op_lits.reserve(no_operands);
      if(no_operands >= 1)
        cache_key.op_lits.push_back(to_lit_vec(op0_bv));
      if(no_operands >= 2)
        cache_key.op_lits.push_back(to_lit_vec(op1_bv));
      if(no_operands >= 3)
        cache_key.op_lits.push_back(to_lit_vec(op2_bv));

      const bool is_commutative =
        cache_key.op_tag == ID_mult || cache_key.op_tag == ID_floatbv_plus ||
        cache_key.op_tag == ID_floatbv_mult ||
        cache_key.op_tag == ID_floatbv_fma ||
        // only a correctly rounded hypot is known to be symmetric
        (config_.dyadic_libm_ulp == 0 &&
         (cache_key.op_tag == "__CPROVER_dyadic_math_hypot" ||
          cache_key.op_tag == "__CPROVER_dyadic_math_hypotf"));
      if(
        is_commutative && cache_key.op_lits.size() >= 2 &&
        cache_key.op_lits[1] < cache_key.op_lits[0])
      {
        std::swap(cache_key.op_lits[0], cache_key.op_lits[1]);
      }

      const auto hit = approx_cache.find(cache_key);
      if(hit != approx_cache.end())
      {
        congruence_hits++;
        bv = hit->second.result_bv;
        dep_trail.resize(op_frame);
        dep_trail.push_back(hit->second.approx_id);
        return *approx_by_id[hit->second.approx_id];
      }
    }

    approximations.push_back(approximationt(approximations.size()));
    approximationt &a = approximations.back();
    approx_by_id.push_back(&a);

    a.expr = expr;
    a.no_operands = no_operands;
    a.op0_bv = std::move(op0_bv);
    a.op1_bv = std::move(op1_bv);
    a.op2_bv = std::move(op2_bv);
    a.rm_bv = std::move(rm_bv);
    a.result_bv = prop.new_variables(width);

    set_frozen(a.result_bv);
    if(no_operands >= 1)
      set_frozen(a.op0_bv);
    if(no_operands >= 2)
      set_frozen(a.op1_bv);
    if(no_operands >= 3)
      set_frozen(a.op2_bv);
    if(!a.rm_bv.empty())
      set_frozen(a.rm_bv);

    a.cell_active_lit = prop.new_variable();
    prop.set_frozen(a.cell_active_lit);
    a.add_over_assumption(a.cell_active_lit);

    if(share_result)
    {
      approx_cache.emplace(
        std::move(cache_key), approx_cache_entryt{a.result_bv, a.id_nr});
    }

    a.upstream_deps.reserve(dep_trail.size() - op_frame);
    for(std::size_t i = op_frame; i < dep_trail.size(); ++i)
    {
      if(dep_trail[i] != a.id_nr)
        a.upstream_deps.push_back(dep_trail[i]);
    }
    std::sort(a.upstream_deps.begin(), a.upstream_deps.end());
    a.upstream_deps.erase(
      std::unique(a.upstream_deps.begin(), a.upstream_deps.end()),
      a.upstream_deps.end());

    const std::size_t self_grp = get_or_create_dep_group({a.id_nr});
    record_bv_dep_group(a.result_bv, self_grp);
    dep_trail.resize(op_frame);
    dep_trail.push_back(a.id_nr);

    bv = a.result_bv;
    if(config_.dyadic_class_lemmas)
      add_class_lemmas(a);
    initialize(a);
    return a;
  }

  approximations.push_back(approximationt(approximations.size()));
  approximationt &a = approximations.back();
  approx_by_id.push_back(&a);

  a.expr = expr;
  a.result_bv = prop.new_variables(width);
  set_frozen(a.result_bv);

  if(expr.id() == ID_floatbv_fma)
  {
    const auto &fma_expr = to_floatbv_fma_expr(expr);
    a.no_operands = 3;
    a.op0_bv = convert_bv(fma_expr.op_multiply_lhs());
    a.op1_bv = convert_bv(fma_expr.op_multiply_rhs());
    a.op2_bv = convert_bv(fma_expr.op_add());
    a.rm_bv = convert_bv(fma_expr.rounding_mode());
    set_frozen(a.op0_bv);
    set_frozen(a.op1_bv);
    set_frozen(a.op2_bv);
    set_frozen(a.rm_bv);
  }
  else if(can_cast_expr<ieee_float_op_exprt>(expr))
  {
    const auto &float_op = to_ieee_float_op_expr(expr);
    a.no_operands = 2;
    a.op0_bv = convert_bv(float_op.lhs());
    a.op1_bv = convert_bv(float_op.rhs());
    a.rm_bv = convert_bv(float_op.rounding_mode());
    set_frozen(a.op0_bv);
    set_frozen(a.op1_bv);
    set_frozen(a.rm_bv);
  }
  else if(expr.id() == ID_function_application)
  {
    const auto &app = to_function_application_expr(expr);
    if(app.arguments().size() == 1)
    {
      a.no_operands = 1;
      a.op0_bv = convert_bv(app.arguments()[0]);
      set_frozen(a.op0_bv);
    }
    else if(app.arguments().size() == 2)
    {
      a.no_operands = 2;
      a.op0_bv = convert_bv(app.arguments()[0]);
      a.op1_bv = convert_bv(app.arguments()[1]);
      set_frozen(a.op0_bv);
      set_frozen(a.op1_bv);
    }
    else
      UNREACHABLE;
  }
  else
  {
    a.no_operands = expr.operands().size();
    if(a.no_operands == 1)
    {
      a.op0_bv = convert_bv(to_unary_expr(expr).op());
      set_frozen(a.op0_bv);
    }
    else if(a.no_operands == 2)
    {
      a.op0_bv = convert_bv(to_binary_expr(expr).op0());
      a.op1_bv = convert_bv(to_binary_expr(expr).op1());
      set_frozen(a.op0_bv);
      set_frozen(a.op1_bv);
    }
    else
      UNREACHABLE;
  }

  bv = a.result_bv;

  initialize(a);

  return a;
}

std::string bv_refinementt::approximationt::as_string() const
{
  return std::to_string(id_nr) + "/" + id2string(expr.id());
}
