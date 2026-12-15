/*******************************************************************\

Module: Unit tests for Adaptive Dyadic MRA Refinement

Author: CBMC Contributors

\*******************************************************************/

/// \file
/// Unit tests for Adaptive Dyadic MRA Refinement (--refine-dyadic)

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/bv_arithmetic.h>
#include <util/cout_message.h>
#include <util/floatbv_expr.h>
#include <util/ieee_float.h>
#include <util/mathematical_expr.h>
#include <util/mathematical_types.h>
#include <util/std_expr.h>

#include <solvers/flattening/bv_pointers.h>
#include <solvers/floatbv/float_utils.h>
#include <solvers/refinement/bv_refinement.h>
#include <solvers/refinement/dyadic_interval.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

#include <cmath>
#include <random>

namespace
{
mp_integer pack_int(const mp_integer &val, std::size_t width, bool is_signed)
{
  bv_spect spec;
  spec.width = width;
  spec.is_signed = is_signed;
  bv_arithmetict arith(spec);
  arith.from_integer(val);
  return arith.pack();
}

mp_integer eval_int_op(
  const irep_idt &op_id,
  const mp_integer &x0,
  const mp_integer &x1,
  std::size_t width,
  bool is_signed)
{
  const mp_integer raw = eval_int_exact_raw(
    op_id,
    pack_int_value(x0, width),
    pack_int_value(x1, width),
    width,
    is_signed);
  return unpack_int_value(raw, width, is_signed);
}
} // namespace

SCENARIO(
  "bv_refinementt dyadic mode instantiation",
  "[core][solvers][refinement][dyadic]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  GIVEN("A bv_refinementt solver with refine_dyadic enabled")
  {
    satcheck_no_simplifiert satcheck(message_handler);
    bv_refinementt::infot info;
    info.ns = &empty_namespace;
    info.prop = &satcheck;
    info.message_handler = &message_handler;
    info.refine_arrays = true;
    info.refine_arithmetic = true;
    info.refine_dyadic = true;

    REQUIRE(info.dyadic_initial_bits == std::nullopt);
    REQUIRE(info.dyadic_step_bits == 3);
    REQUIRE(info.max_dyadic_splits == 64);
    REQUIRE(!info.dyadic_underapprox);

    bv_refinementt solver(info);

    signedbv_typet s16(16);
    symbol_exprt a("a", s16);
    symbol_exprt b("b", s16);

    solver << equal_exprt(a, from_integer(7, s16));
    solver << equal_exprt(b, from_integer(6, s16));

    THEN("A satisfiable multiplication check returns SAT")
    {
      auto assumption = equal_exprt(mult_exprt(a, b), from_integer(42, s16));
      REQUIRE(
        solver(assumption) == decision_proceduret::resultt::D_SATISFIABLE);
    }

    THEN("An unsatisfiable multiplication check returns UNSAT")
    {
      auto assumption = equal_exprt(mult_exprt(a, b), from_integer(41, s16));
      REQUIRE(
        solver(assumption) == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }
}

TEST_CASE(
  "Integer dyadic cells never straddle signed boundary",
  "[core][solvers][refinement][dyadic]")
{
  // 8-bit signed values at depth 1 split cleanly into [-128, -1] and [0, 127].
  const int_dyadic_cellt neg_cell =
    make_int_dyadic_cell(pack_int(-1, 8, true), 8, true, 1);
  REQUIRE(neg_cell.lo == -128);
  REQUIRE(neg_cell.hi == -1);

  const int_dyadic_cellt min_cell =
    make_int_dyadic_cell(pack_int(-128, 8, true), 8, true, 1);
  REQUIRE(min_cell.lo == -128);
  REQUIRE(min_cell.hi == -1);

  const int_dyadic_cellt pos_cell =
    make_int_dyadic_cell(pack_int(0, 8, true), 8, true, 1);
  REQUIRE(pos_cell.lo == 0);
  REQUIRE(pos_cell.hi == 127);

  const int_dyadic_cellt max_cell =
    make_int_dyadic_cell(pack_int(127, 8, true), 8, true, 1);
  REQUIRE(max_cell.lo == 0);
  REQUIRE(max_cell.hi == 127);

  // Full depth yields exact point interval.
  const int_dyadic_cellt exact_min =
    make_int_dyadic_cell(pack_int(-128, 8, true), 8, true, 8);
  REQUIRE(exact_min.lo == -128);
  REQUIRE(exact_min.hi == -128);

  // 8-bit unsigned at depth 2 for 200 (0b11001000) -> [192, 255].
  const int_dyadic_cellt u_cell =
    make_int_dyadic_cell(pack_int(200, 8, false), 8, false, 2);
  REQUIRE(u_cell.lo == 192);
  REQUIRE(u_cell.hi == 255);
}

TEST_CASE(
  "Integer dyadic op bounds soundness across all 8-bit cells",
  "[core][solvers][refinement][dyadic]")
{
  const std::vector<irep_idt> ops = {ID_mult, ID_div, ID_mod};
  const std::vector<int> samples = {
    -128, -127, -65, -32, -16, -2, -1, 0, 1, 2, 15, 32, 64, 126, 127};

  for(bool is_signed : {true, false})
  {
    const int min_v = is_signed ? -128 : 0;
    const int max_v = is_signed ? 127 : 255;

    for(const irep_idt &op : ops)
    {
      for(unsigned depth : {1u, 4u, 6u, 8u})
      {
        for(int x0 : samples)
        {
          if(x0 < min_v || x0 > max_v)
            continue;
          const int_dyadic_cellt c0 = make_int_dyadic_cell(
            pack_int(x0, 8, is_signed), 8, is_signed, depth);

          for(int x1 : samples)
          {
            if(x1 < min_v || x1 > max_v)
              continue;
            const int_dyadic_cellt c1 = make_int_dyadic_cell(
              pack_int(x1, 8, is_signed), 8, is_signed, depth);
            const int_boundt b = compute_int_op_bounds(op, c0, c1);

            if(depth == 8 && !((op == ID_div || op == ID_mod) && x1 == 0))
            {
              REQUIRE(b.kind == int_boundt::kindt::SINGLE_INTERVAL);
              REQUIRE(b.lo == b.hi);
            }

            // Check every integer pair inside c0 x c1 is contained in b.
            for(mp_integer a = c0.lo; a <= c0.hi; ++a)
            {
              for(mp_integer d = c1.lo; d <= c1.hi; ++d)
              {
                if((op == ID_div || op == ID_mod) && d == 0)
                  continue;
                const mp_integer exact = eval_int_op(op, a, d, 8, is_signed);
                INFO(
                  "op=" << op << " signed=" << is_signed << " depth=" << depth
                        << " a=" << a << " d=" << d << " exact=" << exact);
                REQUIRE(b.contains(exact));
              }
            }
          }
        }
      }
    }
  }
}

TEST_CASE(
  "Integer dyadic differential check against eager bv_pointerst",
  "[core][solvers][refinement][dyadic]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  auto solve_eager = [&](const std::vector<exprt> &constraints)
  {
    satcheckt satcheck(message_handler);
    bv_pointerst solver(empty_namespace, satcheck, message_handler);
    for(const exprt &c : constraints)
      solver << c;
    return solver();
  };

  auto solve_dyadic = [&](const std::vector<exprt> &constraints)
  {
    satcheck_no_simplifiert satcheck(message_handler);
    bv_refinementt::infot info;
    info.ns = &empty_namespace;
    info.prop = &satcheck;
    info.message_handler = &message_handler;
    info.refine_arrays = true;
    info.refine_arithmetic = true;
    info.refine_dyadic = true;
    bv_refinementt solver(info);
    for(const exprt &c : constraints)
      solver << c;
    return solver();
  };

  signedbv_typet s16(16);
  unsignedbv_typet u16(16);
  symbol_exprt x("x", s16), y("y", s16);
  symbol_exprt ux("ux", u16), uy("uy", u16);

  // Q15-like bounded product envelope (UNSAT negated assertion).
  {
    std::vector<exprt> cs = {
      binary_relation_exprt(x, ID_ge, from_integer(-100, s16)),
      binary_relation_exprt(x, ID_le, from_integer(100, s16)),
      binary_relation_exprt(y, ID_ge, from_integer(-50, s16)),
      binary_relation_exprt(y, ID_le, from_integer(50, s16)),
      binary_relation_exprt(mult_exprt(x, y), ID_gt, from_integer(5000, s16))};
    REQUIRE(solve_eager(cs) == decision_proceduret::resultt::D_UNSATISFIABLE);
    REQUIRE(solve_dyadic(cs) == decision_proceduret::resultt::D_UNSATISFIABLE);
  }

  // Signed wrapping multiplication (SAT).
  {
    std::vector<exprt> cs = {
      binary_relation_exprt(x, ID_ge, from_integer(200, s16)),
      binary_relation_exprt(y, ID_ge, from_integer(200, s16)),
      binary_relation_exprt(mult_exprt(x, y), ID_lt, from_integer(0, s16))};
    REQUIRE(solve_eager(cs) == decision_proceduret::resultt::D_SATISFIABLE);
    REQUIRE(solve_dyadic(cs) == decision_proceduret::resultt::D_SATISFIABLE);
  }

  // Unsigned division & modulo invariant (UNSAT negated assertion).
  {
    std::vector<exprt> cs = {
      binary_relation_exprt(ux, ID_ge, from_integer(100, u16)),
      binary_relation_exprt(ux, ID_le, from_integer(300, u16)),
      binary_relation_exprt(uy, ID_ge, from_integer(10, u16)),
      binary_relation_exprt(uy, ID_le, from_integer(20, u16)),
      or_exprt(
        binary_relation_exprt(div_exprt(ux, uy), ID_gt, from_integer(30, u16)),
        binary_relation_exprt(mod_exprt(ux, uy), ID_ge, uy))};
    REQUIRE(solve_eager(cs) == decision_proceduret::resultt::D_UNSATISFIABLE);
    REQUIRE(solve_dyadic(cs) == decision_proceduret::resultt::D_UNSATISFIABLE);
  }
}

TEST_CASE(
  "Host IEEE-754 FMA matches float_utilst::fma across specials and rounding "
  "modes",
  "[core][solvers][refinement][dyadic]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  const ieee_float_spect f32 = ieee_float_spect::single_precision();
  const auto mk_f32 = [&](float v)
  {
    ieee_float_valuet iv(f32);
    iv.from_float(v);
    return iv;
  };

  const std::vector<ieee_float_valuet> vals = {
    mk_f32(0.0f),
    mk_f32(-0.0f),
    mk_f32(1.0f),
    mk_f32(-1.0f),
    mk_f32(1.0f + std::ldexp(1.0f, -23)),
    mk_f32(-(1.0f + std::ldexp(1.0f, -22))),
    mk_f32(std::ldexp(1.0f, -149)),
    mk_f32(-std::ldexp(1.0f, -140)),
    mk_f32(3.4028234e38f),
    mk_f32(-3.4028234e38f),
    ieee_float_valuet::plus_infinity(f32),
    ieee_float_valuet::minus_infinity(f32),
    ieee_float_valuet::NaN(f32)};

  const std::vector<ieee_floatt::rounding_modet> rms = {
    ieee_floatt::ROUND_TO_EVEN,
    ieee_floatt::ROUND_TO_MINUS_INF,
    ieee_floatt::ROUND_TO_PLUS_INF,
    ieee_floatt::ROUND_TO_ZERO};

  for(const ieee_floatt::rounding_modet rm : rms)
  {
    for(const auto &a : vals)
    {
      for(const auto &b : vals)
      {
        for(const auto &c : vals)
        {
          satcheckt sat(message_handler);
          float_utilst fu(sat);
          fu.spec = f32;
          fu.rounding_mode_bits.set(rm);
          const bvt res_bv = fu.fma(
            fu.build_constant(a), fu.build_constant(b), fu.build_constant(c));
          REQUIRE(sat.prop_solve() == propt::resultt::P_SATISFIABLE);
          const ieee_float_valuet hw = fu.get(res_bv);
          const ieee_float_valuet host = ieee_float_eval_fma(a, b, c, rm);
          INFO(
            "rm=" << static_cast<int>(rm) << " a=" << a << " b=" << b
                  << " c=" << c);
          REQUIRE(host.pack() == hw.pack());
        }
      }
    }
  }
}

TEST_CASE(
  "Float dyadic cells and binary/FMA bounds soundness",
  "[core][solvers][refinement][dyadic]")
{
  const ieee_float_spect f32 = ieee_float_spect::single_precision();
  const auto mk = [&](float v)
  {
    ieee_float_valuet iv(f32);
    iv.from_float(v);
    return iv;
  };

  // Depth 0 subnormal must exclude 0.
  const float_dyadic_cellt sub_cell =
    make_float_dyadic_cell(f32, mk(std::ldexp(1.0f, -140)).pack(), 0);
  REQUIRE(sub_cell.cell_class == float_cell_classt::FINITE_NONZERO);
  REQUIRE(sub_cell.excludes_zero);
  REQUIRE(sub_cell.lo.pack() == 1);
  REQUIRE(!sub_cell.lo.is_zero());

  // Negative cell preserves lo <= hi < 0.
  const float_dyadic_cellt neg_cell =
    make_float_dyadic_cell(f32, mk(-3.5f).pack(), 2);
  REQUIRE(neg_cell.cell_class == float_cell_classt::FINITE_NONZERO);
  REQUIRE(neg_cell.lo < neg_cell.hi);
  REQUIRE(neg_cell.hi < mk(0.0f));

  // Verify corner containment for +, -, *, /, fma across diverse cells.
  const std::vector<float> seeds = {
    0.0f,
    -0.0f,
    1.0f,
    -1.0f,
    1.375f,
    -2.625f,
    std::ldexp(1.0f, -140),
    -std::ldexp(1.0f, -135),
    1e20f,
    -1e20f};
  const std::vector<irep_idt> bin_ops = {
    ID_floatbv_plus, ID_floatbv_minus, ID_floatbv_mult, ID_floatbv_div};

  for(unsigned depth : {0u, 4u, 23u})
  {
    for(float sx : seeds)
    {
      const float_dyadic_cellt cx =
        make_float_dyadic_cell(f32, mk(sx).pack(), depth);
      for(float sy : seeds)
      {
        const float_dyadic_cellt cy =
          make_float_dyadic_cell(f32, mk(sy).pack(), depth);

        for(const irep_idt &op : bin_ops)
        {
          const float_boundt b =
            compute_float_op_bounds(op, {cx, cy}, ieee_floatt::ROUND_TO_EVEN);

          ieee_floatt ox(mk(sx), ieee_floatt::ROUND_TO_EVEN);
          ieee_floatt oy(mk(sy), ieee_floatt::ROUND_TO_EVEN);
          if(op == ID_floatbv_plus)
            ox += oy;
          else if(op == ID_floatbv_minus)
            ox -= oy;
          else if(op == ID_floatbv_mult)
            ox *= oy;
          else
            ox /= oy;

          if(ox.is_NaN())
            ox = ieee_floatt(
              ieee_float_valuet::NaN(f32), ieee_floatt::ROUND_TO_EVEN);

          REQUIRE(!b.excludes_witness(ox));
        }

        const float_dyadic_cellt cz =
          make_float_dyadic_cell(f32, mk(-1.5f).pack(), depth);
        const float_boundt bf = compute_float_op_bounds(
          ID_floatbv_fma, {cx, cy, cz}, ieee_floatt::ROUND_TO_EVEN);
        const ieee_float_valuet exact_fma = ieee_float_eval_fma(
          mk(sx), mk(sy), mk(-1.5f), ieee_floatt::ROUND_TO_EVEN);
        REQUIRE(!bf.excludes_witness(exact_fma));
      }
    }
  }
}

TEST_CASE(
  "Float dyadic solver differential check vs eager bv_pointerst",
  "[core][solvers][refinement][dyadic]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  auto solve_eager = [&](const std::vector<exprt> &cs)
  {
    satcheckt sat(message_handler);
    bv_pointerst solver(empty_namespace, sat, message_handler);
    for(const exprt &c : cs)
      solver << c;
    return solver();
  };

  auto solve_dyadic = [&](const std::vector<exprt> &cs)
  {
    satcheck_no_simplifiert sat(message_handler);
    bv_refinementt::infot info;
    info.ns = &empty_namespace;
    info.prop = &sat;
    info.message_handler = &message_handler;
    info.refine_arrays = true;
    info.refine_arithmetic = true;
    info.refine_dyadic = true;
    bv_refinementt solver(info);
    for(const exprt &c : cs)
      solver << c;
    return solver();
  };

  const floatbv_typet f32 = ieee_float_spect::single_precision().to_type();
  const auto rm = ieee_floatt::rounding_mode_expr(ieee_floatt::ROUND_TO_EVEN);
  const auto fconst = [&](float v)
  {
    ieee_float_valuet iv(f32);
    iv.from_float(v);
    return iv.to_expr();
  };

  symbol_exprt x("x", f32), y("y", f32);

  // Bounded float multiplication & addition envelope (UNSAT).
  {
    const ieee_float_op_exprt prod(x, ID_floatbv_mult, y, rm);
    const ieee_float_op_exprt sum(prod, ID_floatbv_plus, fconst(1.0f), rm);
    std::vector<exprt> cs = {
      binary_relation_exprt(x, ID_ge, fconst(1.0f)),
      binary_relation_exprt(x, ID_le, fconst(2.0f)),
      binary_relation_exprt(y, ID_ge, fconst(3.0f)),
      binary_relation_exprt(y, ID_le, fconst(4.0f)),
      binary_relation_exprt(sum, ID_gt, fconst(9.0f))};
    REQUIRE(solve_eager(cs) == decision_proceduret::resultt::D_UNSATISFIABLE);
    REQUIRE(solve_dyadic(cs) == decision_proceduret::resultt::D_UNSATISFIABLE);
  }

  // FMA single-rounding precision check (SAT when asserting double-rounded != FMA).
  {
    const floatbv_fma_exprt fma_e(x, y, fconst(-1.0f), rm);
    const ieee_float_op_exprt mul_e(x, ID_floatbv_mult, y, rm);
    const ieee_float_op_exprt add_e(mul_e, ID_floatbv_plus, fconst(-1.0f), rm);
    std::vector<exprt> cs = {
      binary_relation_exprt(x, ID_ge, fconst(1.0f)),
      binary_relation_exprt(x, ID_le, fconst(2.0f)),
      binary_relation_exprt(y, ID_ge, fconst(0.5f)),
      binary_relation_exprt(y, ID_le, fconst(1.0f)),
      ieee_float_notequal_exprt(fma_e, add_e)};
    REQUIRE(solve_eager(cs) == decision_proceduret::resultt::D_SATISFIABLE);
    REQUIRE(solve_dyadic(cs) == decision_proceduret::resultt::D_SATISFIABLE);
  }
}

TEST_CASE(
  "Unary <math.h> dyadic cell bounds cover specials, extrema, and random "
  "samples",
  "[core][solvers][refinement][dyadic]")
{
  const ieee_float_spect f32 = ieee_float_spect::single_precision();
  const ieee_float_spect f64 = ieee_float_spect::double_precision();

  const auto mk32 = [&](float v)
  {
    ieee_float_valuet iv(f32);
    iv.from_float(v);
    return iv;
  };
  const auto mk64 = [&](double v)
  {
    ieee_float_valuet iv(f64);
    iv.from_double(v);
    return iv;
  };

  const std::vector<dyadic_math_opt> ops = {
    dyadic_math_opt::SIN,
    dyadic_math_opt::COS,
    dyadic_math_opt::EXP,
    dyadic_math_opt::LOG,
    dyadic_math_opt::SQRT,
    dyadic_math_opt::ATAN};

  const auto eval_f32 = [&](dyadic_math_opt op, float x)
  {
    float r = 0.0f;
    switch(op)
    {
    case dyadic_math_opt::SIN:
      r = std::sin(x);
      break;
    case dyadic_math_opt::COS:
      r = std::cos(x);
      break;
    case dyadic_math_opt::EXP:
      r = std::exp(x);
      break;
    case dyadic_math_opt::LOG:
      r = std::log(x);
      break;
    case dyadic_math_opt::SQRT:
      r = std::sqrt(x);
      break;
    case dyadic_math_opt::ATAN:
      r = std::atan(x);
      break;
    }
    ieee_float_valuet iv = mk32(r);
    if(iv.is_NaN())
      iv = ieee_float_valuet::NaN(f32);
    return iv;
  };

  const auto eval_f64 = [&](dyadic_math_opt op, double x)
  {
    double r = 0.0;
    switch(op)
    {
    case dyadic_math_opt::SIN:
      r = std::sin(x);
      break;
    case dyadic_math_opt::COS:
      r = std::cos(x);
      break;
    case dyadic_math_opt::EXP:
      r = std::exp(x);
      break;
    case dyadic_math_opt::LOG:
      r = std::log(x);
      break;
    case dyadic_math_opt::SQRT:
      r = std::sqrt(x);
      break;
    case dyadic_math_opt::ATAN:
      r = std::atan(x);
      break;
    }
    ieee_float_valuet iv = mk64(r);
    if(iv.is_NaN())
      iv = ieee_float_valuet::NaN(f64);
    return iv;
  };

  // Special & stationary-point test vectors for float and double.
  const std::vector<float> f32_pts = {
    0.0f,
    -0.0f,
    1.0f,
    -1.0f,
    1.5707964f,
    -1.5707964f,
    3.1415927f,
    -3.1415927f,
    6.2831855f,
    100.0f,
    -100.0f,
    1e20f,
    std::ldexp(1.0f, -140),
    -std::ldexp(1.0f, -140),
    std::numeric_limits<float>::infinity(),
    -std::numeric_limits<float>::infinity(),
    std::numeric_limits<float>::quiet_NaN()};

  for(const dyadic_math_opt op : ops)
  {
    for(unsigned depth : {0u, 3u, 10u, 23u})
    {
      for(float x : f32_pts)
      {
        const float_dyadic_cellt cell =
          make_float_dyadic_cell(f32, mk32(x).pack(), depth);
        const float_boundt b = compute_unary_math_bounds(op, cell);
        REQUIRE(!b.excludes_witness(eval_f32(op, x)));

        if(cell.cell_class == float_cell_classt::FINITE_NONZERO)
        {
          // Endpoints of cell must also be contained.
          REQUIRE(!b.excludes_witness(eval_f32(op, cell.lo.to_float())));
          REQUIRE(!b.excludes_witness(eval_f32(op, cell.hi.to_float())));
        }
      }
    }
  }

  // Stationary points of sin/cos in coarse cells around +-pi/2, 0, pi.
  {
    const float_dyadic_cellt sin_peak =
      make_float_dyadic_cell(f32, mk32(1.5f).pack(), 0);
    const float_boundt sb =
      compute_unary_math_bounds(dyadic_math_opt::SIN, sin_peak);
    REQUIRE(!sb.excludes_witness(mk32(1.0f)));

    const float_dyadic_cellt sin_trough =
      make_float_dyadic_cell(f32, mk32(-1.5f).pack(), 0);
    const float_boundt stb =
      compute_unary_math_bounds(dyadic_math_opt::SIN, sin_trough);
    REQUIRE(!stb.excludes_witness(mk32(-1.0f)));

    const float_dyadic_cellt cos_trough =
      make_float_dyadic_cell(f32, mk32(3.1f).pack(), 0);
    const float_boundt cb =
      compute_unary_math_bounds(dyadic_math_opt::COS, cos_trough);
    REQUIRE(!cb.excludes_witness(mk32(-1.0f)));
  }

  // Double-precision random sampling soundness across 1,000+ cells.
  std::mt19937 rng(42);
  std::uniform_real_distribution<double> dist(-20.0, 20.0);
  for(int trial = 0; trial < 200; ++trial)
  {
    const double x = dist(rng);
    for(const dyadic_math_opt op : ops)
    {
      for(unsigned depth : {0u, 8u, 52u})
      {
        const float_dyadic_cellt cell =
          make_float_dyadic_cell(f64, mk64(x).pack(), depth);
        const float_boundt b = compute_unary_math_bounds(op, cell);
        REQUIRE(!b.excludes_witness(eval_f64(op, x)));
      }
    }
  }
}

TEST_CASE(
  "Unary math solver 1D dyadic MRA refinement checks",
  "[core][solvers][refinement][dyadic]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  const floatbv_typet f32 = ieee_float_spect::single_precision().to_type();
  const mathematical_function_typet fn_type({f32}, f32);
  const auto fconst = [&](float v)
  {
    ieee_float_valuet iv(f32);
    iv.from_float(v);
    return iv.to_expr();
  };

  auto run_dyadic = [&](const std::vector<exprt> &cs)
  {
    satcheck_no_simplifiert sat(message_handler);
    bv_refinementt::infot info;
    info.ns = &empty_namespace;
    info.prop = &sat;
    info.message_handler = &message_handler;
    info.refine_arrays = true;
    info.refine_arithmetic = true;
    info.refine_dyadic = true;
    bv_refinementt solver(info);
    for(const exprt &c : cs)
      solver << c;
    return solver();
  };

  symbol_exprt x("x", f32);
  const symbol_exprt sinf_sym("__CPROVER_dyadic_math_sinf", fn_type);
  const function_application_exprt sin_x(sinf_sym, {x});

  // sinf(x) <= 1.0f for x in [0, 3] is valid -> negated assertion UNSAT.
  {
    std::vector<exprt> cs = {
      binary_relation_exprt(x, ID_ge, fconst(0.0f)),
      binary_relation_exprt(x, ID_le, fconst(3.0f)),
      binary_relation_exprt(sin_x, ID_gt, fconst(1.0f))};
    REQUIRE(run_dyadic(cs) == decision_proceduret::resultt::D_UNSATISFIABLE);
  }

  // sinf(x) > 0.99f is SAT (e.g., x near pi/2).
  {
    std::vector<exprt> cs = {
      binary_relation_exprt(x, ID_ge, fconst(1.0f)),
      binary_relation_exprt(x, ID_le, fconst(2.0f)),
      binary_relation_exprt(sin_x, ID_gt, fconst(0.99f))};
    REQUIRE(run_dyadic(cs) == decision_proceduret::resultt::D_SATISFIABLE);
  }
}

TEST_CASE(
  "Multi-octave float prefix cells and unary math bounds",
  "[core][solvers][refinement][dyadic]")
{
  const ieee_float_spect f32 = ieee_float_spect::single_precision();
  const ieee_float_spect f64 = ieee_float_spect::double_precision();

  const auto mk32 = [&](float v)
  {
    ieee_float_valuet iv(f32);
    iv.from_float(v);
    return iv;
  };
  const auto mk64 = [&](double v)
  {
    ieee_float_valuet iv(f64);
    iv.from_double(v);
    return iv;
  };

  // prefix_bits=1 on 0.5f covers (0, FLT_MAX] excluding 0 and Inf/NaN.
  const float_dyadic_cellt c1 =
    make_float_prefix_cell(f32, mk32(0.5f).pack(), 1);
  REQUIRE(c1.excludes_zero);
  REQUIRE(c1.excludes_inf_nan);
  REQUIRE(c1.lo.pack() == 1);
  REQUIRE(c1.hi.pack() == ieee_float_valuet::fltmax(f32).pack());

  // prefix_bits=2 on 0.5f covers (0, 2.0) -> exp <= exp(2.0) < 8.
  const float_dyadic_cellt c2 =
    make_float_prefix_cell(f32, mk32(0.5f).pack(), 2);
  REQUIRE(c2.excludes_zero);
  REQUIRE(!c2.excludes_inf_nan);
  const float_boundt b_exp =
    compute_unary_math_bounds(dyadic_math_opt::EXP, c2);
  REQUIRE(b_exp.kind == float_boundt::kindt::INTERVAL);
  REQUIRE(b_exp.lo >= mk32(1.0f));
  REQUIRE(b_exp.hi <= mk32(8.0f));

  // prefix_bits on double spans wide ranges cleanly without overflow/NaN.
  for(unsigned p : {1u, 2u, 5u, 12u, 64u})
  {
    const float_dyadic_cellt cd =
      make_float_prefix_cell(f64, mk64(0.5).pack(), p);
    REQUIRE(cd.lo <= mk64(0.5));
    REQUIRE(cd.hi >= mk64(0.5));
    const float_boundt bd = compute_unary_math_bounds(dyadic_math_opt::EXP, cd);
    REQUIRE(!bd.excludes_witness(mk64(std::exp(0.5))));
  }
}

TEST_CASE(
  "Phase 5 coarse prefix binary/FMA bounds, wide double trig, and multi-op "
  "chains",
  "[core][solvers][refinement][dyadic]")
{
  const ieee_float_spect f32 = ieee_float_spect::single_precision();
  const ieee_float_spect f64 = ieee_float_spect::double_precision();

  const auto mk32 = [&](float v)
  {
    ieee_float_valuet iv(f32);
    iv.from_float(v);
    return iv;
  };
  const auto mk64 = [&](double v)
  {
    ieee_float_valuet iv(f64);
    iv.from_double(v);
    return iv;
  };

  // Coarse prefix cells on binary/ternary floatbv ops (+, -, *, /, fma).
  {
    const std::vector<float> f_vals = {0.25f, 1.5f, -3.5f, 10.0f, -0.0f};
    const std::vector<double> d_vals = {0.25, 1.5, -3.5, 10.0, -0.0};
    const std::vector<irep_idt> bin_ops = {
      ID_floatbv_plus, ID_floatbv_minus, ID_floatbv_mult, ID_floatbv_div};

    for(unsigned p : {1u, 2u, 5u, 12u})
    {
      for(float a : f_vals)
      {
        const float_dyadic_cellt ca =
          make_float_prefix_cell(f32, mk32(a).pack(), p);
        for(float b : f_vals)
        {
          const float_dyadic_cellt cb =
            make_float_prefix_cell(f32, mk32(b).pack(), p);
          for(const irep_idt &op : bin_ops)
          {
            const float_boundt bound =
              compute_float_op_bounds(op, {ca, cb}, ieee_floatt::ROUND_TO_EVEN);
            ieee_floatt ox(mk32(a), ieee_floatt::ROUND_TO_EVEN);
            const ieee_floatt oy(mk32(b), ieee_floatt::ROUND_TO_EVEN);
            if(op == ID_floatbv_plus)
              ox += oy;
            else if(op == ID_floatbv_minus)
              ox -= oy;
            else if(op == ID_floatbv_mult)
              ox *= oy;
            else
              ox /= oy;
            if(ox.is_NaN())
              ox = ieee_floatt(
                ieee_float_valuet::NaN(f32), ieee_floatt::ROUND_TO_EVEN);
            REQUIRE(!bound.excludes_witness(ox));
          }
          const float_dyadic_cellt cc =
            make_float_prefix_cell(f32, mk32(-1.25f).pack(), p);
          const float_boundt bf = compute_float_op_bounds(
            ID_floatbv_fma, {ca, cb, cc}, ieee_floatt::ROUND_TO_EVEN);
          REQUIRE(!bf.excludes_witness(ieee_float_eval_fma(
            mk32(a), mk32(b), mk32(-1.25f), ieee_floatt::ROUND_TO_EVEN)));
        }
      }

      for(double a : d_vals)
      {
        const float_dyadic_cellt ca =
          make_float_prefix_cell(f64, mk64(a).pack(), p);
        for(double b : d_vals)
        {
          const float_dyadic_cellt cb =
            make_float_prefix_cell(f64, mk64(b).pack(), p);
          for(const irep_idt &op : bin_ops)
          {
            const float_boundt bound =
              compute_float_op_bounds(op, {ca, cb}, ieee_floatt::ROUND_TO_EVEN);
            ieee_floatt ox(mk64(a), ieee_floatt::ROUND_TO_EVEN);
            const ieee_floatt oy(mk64(b), ieee_floatt::ROUND_TO_EVEN);
            if(op == ID_floatbv_plus)
              ox += oy;
            else if(op == ID_floatbv_minus)
              ox -= oy;
            else if(op == ID_floatbv_mult)
              ox *= oy;
            else
              ox /= oy;
            if(ox.is_NaN())
              ox = ieee_floatt(
                ieee_float_valuet::NaN(f64), ieee_floatt::ROUND_TO_EVEN);
            REQUIRE(!bound.excludes_witness(ox));
          }
          const float_dyadic_cellt cc =
            make_float_prefix_cell(f64, mk64(-1.25).pack(), p);
          const float_boundt bf = compute_float_op_bounds(
            ID_floatbv_fma, {ca, cb, cc}, ieee_floatt::ROUND_TO_EVEN);
          REQUIRE(!bf.excludes_witness(ieee_float_eval_fma(
            mk64(a), mk64(b), mk64(-1.25), ieee_floatt::ROUND_TO_EVEN)));
        }
      }
    }
  }

  // Wide-angle double sin/cos non-point intervals for |x| in [500, 500000].
  {
    const std::vector<double> centers = {1000.0, -1000.0, 100000.0};
    for(double cx : centers)
    {
      for(dyadic_math_opt op : {dyadic_math_opt::SIN, dyadic_math_opt::COS})
      {
        // prefix_bits = 30 yields cell width <= 0.25 even at |x| = 100000,
        // tighter than [-1, 1] while containing any stationary extrema.
        const float_dyadic_cellt cell =
          make_float_prefix_cell(f64, mk64(cx).pack(), 30);
        const float_boundt b = compute_unary_math_bounds(op, cell);
        REQUIRE(b.kind == float_boundt::kindt::INTERVAL);
        REQUIRE((b.lo > mk64(-1.0) || b.hi < mk64(1.0)));

        const double lo_d = cell.lo.to_double();
        const double hi_d = cell.hi.to_double();
        for(int s = 0; s <= 16; ++s)
        {
          const double xs =
            lo_d + (hi_d - lo_d) * (static_cast<double>(s) / 16.0);
          const double ys =
            (op == dyadic_math_opt::SIN) ? std::sin(xs) : std::cos(xs);
          REQUIRE(!b.excludes_witness(mk64(ys)));
        }
      }
    }

    // Stationary point near 1000.0: 637 * pi / 2 ~ 1000.597260
    const double stat_x = 637.0 * 1.57079632679489661923;
    const float_dyadic_cellt stat_cell =
      make_float_prefix_cell(f64, mk64(stat_x).pack(), 20);
    const float_boundt stat_b =
      compute_unary_math_bounds(dyadic_math_opt::SIN, stat_cell);
    REQUIRE(!stat_b.excludes_witness(mk64(1.0)));
    REQUIRE(!stat_b.excludes_witness(mk64(std::sin(stat_x))));
  }

  // Multi-operator chained double UNSAT and SAT differential checks.
  {
    console_message_handlert message_handler;
    message_handler.set_verbosity(0);

    auto solve_eager = [&](const std::vector<exprt> &cs)
    {
      satcheckt sat(message_handler);
      bv_pointerst solver(empty_namespace, sat, message_handler);
      for(const exprt &c : cs)
        solver << c;
      return solver();
    };

    auto solve_dyadic = [&](const std::vector<exprt> &cs)
    {
      satcheck_no_simplifiert sat(message_handler);
      bv_refinementt::infot info;
      info.ns = &empty_namespace;
      info.prop = &sat;
      info.message_handler = &message_handler;
      info.refine_arrays = true;
      info.refine_arithmetic = true;
      info.refine_dyadic = true;
      bv_refinementt solver(info);
      for(const exprt &c : cs)
        solver << c;
      return solver();
    };

    const floatbv_typet f64_t = f64.to_type();
    const auto rm = ieee_floatt::rounding_mode_expr(ieee_floatt::ROUND_TO_EVEN);
    const auto dconst = [&](double v)
    {
      ieee_float_valuet iv(f64_t);
      iv.from_double(v);
      return iv.to_expr();
    };

    symbol_exprt a("a", f64_t), b("b", f64_t), c("c", f64_t), d("d", f64_t);
    symbol_exprt t1("t1", f64_t), t2("t2", f64_t);

    // Sequential SSA-style chain: t1 = a * b; t2 = c * d; r = t1 * t2.
    {
      std::vector<exprt> cs = {
        binary_relation_exprt(a, ID_ge, dconst(1.0)),
        binary_relation_exprt(a, ID_le, dconst(2.0)),
        binary_relation_exprt(b, ID_ge, dconst(1.0)),
        binary_relation_exprt(b, ID_le, dconst(2.0)),
        binary_relation_exprt(c, ID_ge, dconst(1.0)),
        binary_relation_exprt(c, ID_le, dconst(2.0)),
        binary_relation_exprt(d, ID_ge, dconst(1.0)),
        binary_relation_exprt(d, ID_le, dconst(2.0)),
        equal_exprt(t1, ieee_float_op_exprt(a, ID_floatbv_mult, b, rm)),
        equal_exprt(t2, ieee_float_op_exprt(c, ID_floatbv_mult, d, rm)),
        binary_relation_exprt(
          ieee_float_op_exprt(t1, ID_floatbv_mult, t2, rm),
          ID_gt,
          dconst(16.1))};
      REQUIRE(solve_eager(cs) == decision_proceduret::resultt::D_UNSATISFIABLE);
      REQUIRE(
        solve_dyadic(cs) == decision_proceduret::resultt::D_UNSATISFIABLE);
    }

    // Nested chain SAT check: ((a * b) * (c * d)) > 15.0 is SAT.
    {
      const ieee_float_op_exprt ab(a, ID_floatbv_mult, b, rm);
      const ieee_float_op_exprt cd(c, ID_floatbv_mult, d, rm);
      const ieee_float_op_exprt abcd(ab, ID_floatbv_mult, cd, rm);
      std::vector<exprt> cs = {
        binary_relation_exprt(a, ID_ge, dconst(1.0)),
        binary_relation_exprt(a, ID_le, dconst(2.0)),
        binary_relation_exprt(b, ID_ge, dconst(1.0)),
        binary_relation_exprt(b, ID_le, dconst(2.0)),
        binary_relation_exprt(c, ID_ge, dconst(1.0)),
        binary_relation_exprt(c, ID_le, dconst(2.0)),
        binary_relation_exprt(d, ID_ge, dconst(1.0)),
        binary_relation_exprt(d, ID_le, dconst(2.0)),
        binary_relation_exprt(abcd, ID_gt, dconst(15.0))};
      REQUIRE(solve_eager(cs) == decision_proceduret::resultt::D_SATISFIABLE);
      REQUIRE(solve_dyadic(cs) == decision_proceduret::resultt::D_SATISFIABLE);
    }
  }

  // Closed float ladder cells + float_cell_contains + compute_float_op_bounds.
  {
    const std::vector<double> vals = {
      0.0,
      -0.0,
      0.75,
      -0.75,
      1.0,
      -1.0,
      1.25,
      -1.5,
      std::ldexp(1.0, -140),
      -std::ldexp(1.0, -140)};
    const std::vector<irep_idt> bin_ops = {
      ID_floatbv_plus, ID_floatbv_minus, ID_floatbv_mult, ID_floatbv_div};

    for(const auto &spec : {f32, f64})
    {
      const ieee_float_valuet zero = ieee_float_valuet::zero(spec);
      for(unsigned lvl : {0u, 1u, 2u, 3u, 6u, 20u, 25u})
      {
        for(double vx : vals)
        {
          ieee_float_valuet ivx(spec);
          if(spec == f32)
            ivx.from_float(static_cast<float>(vx));
          else
            ivx.from_double(vx);

          const float_dyadic_cellt cx =
            make_float_ladder_cell(spec, ivx.pack(), true, lvl);
          REQUIRE(float_cell_contains(cx, ivx));

          const float_dyadic_cellt cx_nz =
            make_float_ladder_cell(spec, ivx.pack(), false, lvl);
          REQUIRE(float_cell_contains(cx_nz, ivx));
          if(cx_nz.cell_class == float_cell_classt::FINITE_INTERVAL)
            REQUIRE(!(cx_nz.lo <= zero && cx_nz.hi >= zero));

          for(double vy : vals)
          {
            ieee_float_valuet ivy(spec);
            if(spec == f32)
              ivy.from_float(static_cast<float>(vy));
            else
              ivy.from_double(vy);

            const float_dyadic_cellt cy =
              make_float_ladder_cell(spec, ivy.pack(), true, lvl);
            const float_dyadic_cellt cy_div =
              make_float_ladder_cell(spec, ivy.pack(), false, lvl);

            for(const irep_idt &op : bin_ops)
            {
              const float_dyadic_cellt &cx_use =
                (op == ID_floatbv_div && ivy.is_zero()) ? cx_nz : cx;
              const float_dyadic_cellt &cy_use =
                (op == ID_floatbv_div) ? cy_div : cy;
              const float_boundt b = compute_float_op_bounds(
                op, {cx_use, cy_use}, ieee_floatt::ROUND_TO_EVEN);
              ieee_floatt ox(ivx, ieee_floatt::ROUND_TO_EVEN);
              const ieee_floatt oy(ivy, ieee_floatt::ROUND_TO_EVEN);
              if(op == ID_floatbv_plus)
                ox += oy;
              else if(op == ID_floatbv_minus)
                ox -= oy;
              else if(op == ID_floatbv_mult)
                ox *= oy;
              else
                ox /= oy;
              if(ox.is_NaN())
                ox = ieee_floatt(
                  ieee_float_valuet::NaN(spec), ieee_floatt::ROUND_TO_EVEN);
              INFO(
                "lvl=" << lvl << " vx=" << vx << " vy=" << vy << " op=" << op
                       << " ox=" << ox);
              REQUIRE(!b.excludes_witness(ox));
            }
          }
        }
      }
    }
  }
}
