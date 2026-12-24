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
#include <sstream>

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
    dyadic_math_opt::TAN,
    dyadic_math_opt::EXP,
    dyadic_math_opt::LOG,
    dyadic_math_opt::SQRT,
    dyadic_math_opt::ATAN,
    dyadic_math_opt::ASIN,
    dyadic_math_opt::ACOS};

  // Use long double reference rounded to float for transcendental ops so the test
  // oracle is independent of host libm ULP bugs (e.g., glibc 2.39 tanf at
  // 0x3fc90fdb nearest pi/2 is 1 ULP off from correctly rounded).
  const auto eval_f32 = [&](dyadic_math_opt op, float x)
  {
    const long double lx = static_cast<long double>(x);
    float r = 0.0f;
    switch(op)
    {
    case dyadic_math_opt::SIN:
      r = static_cast<float>(std::sin(lx));
      break;
    case dyadic_math_opt::COS:
      r = static_cast<float>(std::cos(lx));
      break;
    case dyadic_math_opt::TAN:
      r = static_cast<float>(std::tan(lx));
      break;
    case dyadic_math_opt::EXP:
      r = static_cast<float>(std::exp(lx));
      break;
    case dyadic_math_opt::LOG:
      r = static_cast<float>(std::log(lx));
      break;
    case dyadic_math_opt::SQRT:
      r = std::sqrt(x);
      break;
    case dyadic_math_opt::ATAN:
      r = static_cast<float>(std::atan(lx));
      break;
    case dyadic_math_opt::ASIN:
      r = static_cast<float>(std::asin(lx));
      break;
    case dyadic_math_opt::ACOS:
      r = static_cast<float>(std::acos(lx));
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
    case dyadic_math_opt::TAN:
      r = std::tan(x);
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
    case dyadic_math_opt::ASIN:
      r = std::asin(x);
      break;
    case dyadic_math_opt::ACOS:
      r = std::acos(x);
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

SCENARIO(
  "bv_refinementt dyadic refinement with SAT simplifier",
  "[core][solvers][refinement][dyadic]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  const floatbv_typet f32 = ieee_float_spect::single_precision().to_type();
  const auto rm = ieee_floatt::rounding_mode_expr(ieee_floatt::ROUND_TO_EVEN);
  const auto fconst = [&](float v)
  {
    ieee_float_valuet iv(f32);
    iv.from_float(v);
    return iv.to_expr();
  };

  GIVEN("A bv_refinementt solver backed by satcheckt (simplifier enabled)")
  {
    satcheckt satcheck(message_handler);
    bv_refinementt::infot info;
    info.ns = &empty_namespace;
    info.prop = &satcheck;
    info.message_handler = &message_handler;
    info.refine_arrays = true;
    info.refine_arithmetic = true;
    info.refine_dyadic = true;
    info.max_dyadic_splits = 8;

    bv_refinementt solver(info);

    const signedbv_typet s16(16);
    const symbol_exprt i("i", s16);
    const symbol_exprt j("j", s16);
    const symbol_exprt x("x", f32);
    const symbol_exprt y("y", f32);

    // Constrain integer and float operands so multiple refinement rounds
    // occur across repeated dec_solve() calls on the same SimpSolver.
    solver << binary_relation_exprt(i, ID_ge, from_integer(10, s16));
    solver << binary_relation_exprt(i, ID_le, from_integer(30, s16));
    solver << binary_relation_exprt(j, ID_ge, from_integer(2, s16));
    solver << binary_relation_exprt(j, ID_le, from_integer(5, s16));

    solver << binary_relation_exprt(x, ID_ge, fconst(0.5f));
    solver << binary_relation_exprt(x, ID_le, fconst(2.0f));
    solver << binary_relation_exprt(y, ID_ge, fconst(0.5f));
    solver << binary_relation_exprt(y, ID_le, fconst(2.0f));

    const mathematical_function_typet fn_type({f32}, f32);
    const symbol_exprt sinf_sym("__CPROVER_dyadic_math_sinf", fn_type);
    const symbol_exprt expf_sym("__CPROVER_dyadic_math_expf", fn_type);

    // Register all property handles before the first dec_solve(), matching
    // goto_symex_property_decider's multi-property setup before SimpSolver runs.
    const mult_exprt prod(i, j);
    const div_exprt quot(prod, j);
    const exprt h_int = solver.handle(not_exprt(equal_exprt(quot, i)));

    const ieee_float_op_exprt xy_add(x, ID_floatbv_plus, y, rm);
    const ieee_float_op_exprt yx_add(y, ID_floatbv_plus, x, rm);
    const exprt h_add = solver.handle(not_exprt(equal_exprt(xy_add, yx_add)));

    const floatbv_fma_exprt fma_xy(x, y, fconst(1.0f), rm);
    const exprt h_fma_unsat =
      solver.handle(binary_relation_exprt(fma_xy, ID_gt, fconst(5.1f)));
    const exprt h_fma_sat =
      solver.handle(binary_relation_exprt(fma_xy, ID_gt, fconst(4.5f)));

    const function_application_exprt sin_x(sinf_sym, {x});
    const function_application_exprt exp_x(expf_sym, {x});
    const exprt h_sin =
      solver.handle(binary_relation_exprt(sin_x, ID_gt, fconst(1.01f)));
    const exprt h_exp_unsat =
      solver.handle(binary_relation_exprt(exp_x, ID_lt, fconst(1.6f)));
    const exprt h_exp_sat =
      solver.handle(binary_relation_exprt(exp_x, ID_gt, fconst(7.0f)));

    THEN("Sequential integer, float, FMA, and unary math properties hold")
    {
      REQUIRE(solver(h_int) == decision_proceduret::resultt::D_UNSATISFIABLE);
      REQUIRE(solver(h_add) == decision_proceduret::resultt::D_UNSATISFIABLE);
      REQUIRE(
        solver(h_fma_unsat) == decision_proceduret::resultt::D_UNSATISFIABLE);
      REQUIRE(solver(h_fma_sat) == decision_proceduret::resultt::D_SATISFIABLE);
      REQUIRE(solver(h_sin) == decision_proceduret::resultt::D_UNSATISFIABLE);
      REQUIRE(
        solver(h_exp_unsat) == decision_proceduret::resultt::D_UNSATISFIABLE);
      REQUIRE(solver(h_exp_sat) == decision_proceduret::resultt::D_SATISFIABLE);
    }
  }

  GIVEN("A bv_refinementt solver with dyadic_underapprox and SAT simplifier")
  {
    satcheckt satcheck(message_handler);
    bv_refinementt::infot info;
    info.ns = &empty_namespace;
    info.prop = &satcheck;
    info.message_handler = &message_handler;
    info.refine_arrays = true;
    info.refine_arithmetic = true;
    info.refine_dyadic = true;
    info.dyadic_underapprox = true;

    bv_refinementt solver(info);

    const symbol_exprt x("x", f32);
    const symbol_exprt y("y", f32);
    solver << binary_relation_exprt(x, ID_ge, fconst(1.0f));
    solver << binary_relation_exprt(x, ID_le, fconst(2.0f));
    solver << binary_relation_exprt(y, ID_ge, fconst(1.0f));
    solver << binary_relation_exprt(y, ID_le, fconst(2.0f));

    const ieee_float_op_exprt prod(x, ID_floatbv_mult, y, rm);
    const exprt h_u_unsat =
      solver.handle(binary_relation_exprt(prod, ID_gt, fconst(4.1f)));
    const exprt h_u_sat =
      solver.handle(binary_relation_exprt(prod, ID_gt, fconst(3.5f)));

    THEN("check_UNSAT and is_in_conflict work safely with simplifier")
    {
      REQUIRE(
        solver(h_u_unsat) == decision_proceduret::resultt::D_UNSATISFIABLE);
      REQUIRE(solver(h_u_sat) == decision_proceduret::resultt::D_SATISFIABLE);
    }
  }
}

TEST_CASE(
  "Exhaustive 32768-float linear wavelet envelope sweep",
  "[core][solvers][refinement][dyadic]")
{
  const ieee_float_spect f32 = ieee_float_spect::single_precision();
  const auto mk32 = [&](float v)
  {
    ieee_float_valuet iv(f32);
    iv.from_float(v);
    return iv;
  };

  struct linear_case_t
  {
    dyadic_math_opt op;
    float seed;
  };

  const std::vector<linear_case_t> cases = {
    {dyadic_math_opt::SIN, 0.3f},
    {dyadic_math_opt::SIN, -0.3f},
    {dyadic_math_opt::COS, 0.6f},
    {dyadic_math_opt::COS, -0.6f},
    {dyadic_math_opt::TAN, 0.4f},
    {dyadic_math_opt::TAN, -0.4f},
    {dyadic_math_opt::EXP, 0.6f},
    {dyadic_math_opt::EXP, -0.6f},
    {dyadic_math_opt::LOG, 1.6f},
    {dyadic_math_opt::LOG, 0.6f},
    {dyadic_math_opt::SQRT, 1.5f},
    {dyadic_math_opt::SQRT, 2.5f},
    {dyadic_math_opt::ATAN, 0.6f},
    {dyadic_math_opt::ATAN, -0.6f},
    {dyadic_math_opt::ASIN, 0.4f},
    {dyadic_math_opt::ASIN, -0.4f},
    {dyadic_math_opt::ACOS, 0.4f},
    {dyadic_math_opt::ACOS, -0.4f},
  };

  const auto eval_std = [](dyadic_math_opt op, float x) -> float
  {
    switch(op)
    {
    case dyadic_math_opt::SIN:
      return std::sin(x);
    case dyadic_math_opt::COS:
      return std::cos(x);
    case dyadic_math_opt::TAN:
      return std::tan(x);
    case dyadic_math_opt::EXP:
      return std::exp(x);
    case dyadic_math_opt::LOG:
      return std::log(x);
    case dyadic_math_opt::SQRT:
      return std::sqrt(x);
    case dyadic_math_opt::ATAN:
      return std::atan(x);
    case dyadic_math_opt::ASIN:
      return std::asin(x);
    case dyadic_math_opt::ACOS:
      return std::acos(x);
    }
    UNREACHABLE;
  };

  const mp_integer frac_mod = power(2, f32.f);

  for(const linear_case_t &tc : cases)
  {
    const ieee_float_valuet seed_v = mk32(tc.seed);
    const float_dyadic_cellt cell =
      make_float_dyadic_cell(f32, seed_v.pack(), 8);
    const float_boundt bound = compute_unary_math_bounds(tc.op, cell);

    INFO("op=" << static_cast<int>(tc.op) << " seed=" << tc.seed);
    REQUIRE(bound.kind == float_boundt::kindt::INTERVAL);
    REQUIRE(bound.linear.active);
    REQUIRE(bound.linear.u_bits == 15);

    const mp_integer haar_span =
      ((bound.hi.pack() % frac_mod) - (bound.lo.pack() % frac_mod)) < 0
        ? ((bound.lo.pack() % frac_mod) - (bound.hi.pack() % frac_mod))
        : ((bound.hi.pack() % frac_mod) - (bound.lo.pack() % frac_mod));
    const mp_integer linear_span = bound.linear.c_hi - bound.linear.c_lo;
    REQUIRE(linear_span * 4 < haar_span);

    const std::size_t count = 1u << 15;
    for(std::size_t u = 0; u < count; ++u)
    {
      const mp_integer raw_x = bound.linear.raw_base + mp_integer(u);
      ieee_float_valuet x_v(f32);
      x_v.unpack(raw_x);
      const float x_f = x_v.to_float();
      const float y_f = eval_std(tc.op, x_f);
      ieee_float_valuet y_v = mk32(y_f);
      if(y_v.is_NaN())
        y_v = ieee_float_valuet::NaN(f32);

      INFO("u=" << u << " x=" << x_f << " y=" << y_f);
      REQUIRE(!bound.excludes_unary_witness(raw_x, y_v));
    }
  }
}

TEST_CASE(
  "Domain-straddle and asymptote math soundness",
  "[core][solvers][refinement][dyadic]")
{
  const ieee_float_spect f32 = ieee_float_spect::single_precision();
  const auto mk32 = [&](float v)
  {
    ieee_float_valuet iv(f32);
    iv.from_float(v);
    return iv;
  };
  const ieee_float_valuet nan32 = ieee_float_valuet::NaN(f32);
  const ieee_float_valuet pinf32 = ieee_float_valuet::plus_infinity(f32);
  const ieee_float_valuet ninf32 = ieee_float_valuet::minus_infinity(f32);

  // asinf / acosf cells straddling +1.0f and -1.0f.
  for(const float s : {1.0f, -1.0f})
  {
    const float_dyadic_cellt c_straddle =
      make_float_prefix_cell(f32, mk32(s).pack(), 8);
    for(const dyadic_math_opt op :
        {dyadic_math_opt::ASIN, dyadic_math_opt::ACOS})
    {
      const float_boundt b = compute_unary_math_bounds(op, c_straddle);
      REQUIRE(b.kind == float_boundt::kindt::INTERVAL);
      REQUIRE(b.may_be_nan);
      REQUIRE(!b.linear.active);
      REQUIRE(!b.excludes_witness(nan32));
      const float y_end =
        (op == dyadic_math_opt::ASIN) ? std::asin(s) : std::acos(s);
      REQUIRE(!b.excludes_witness(mk32(y_end)));
      REQUIRE(!b.excludes_witness(mk32(
        (op == dyadic_math_opt::ASIN) ? std::asin(0.8f * s)
                                      : std::acos(0.8f * s))));
    }
  }

  // tanf straddling pi/2 returns [-Inf, +Inf].
  {
    const float_dyadic_cellt c_pole =
      make_float_dyadic_cell(f32, mk32(1.57f).pack(), 2);
    const float_boundt b =
      compute_unary_math_bounds(dyadic_math_opt::TAN, c_pole);
    REQUIRE(b.kind == float_boundt::kindt::INTERVAL);
    REQUIRE(b.lo.pack() == ninf32.pack());
    REQUIRE(b.hi.pack() == pinf32.pack());
  }

  // hypotf(+-Inf, NaN) == +Inf per C99 F.9.4.3.
  {
    const float_dyadic_cellt c_pinf =
      make_float_prefix_cell(f32, pinf32.pack(), 32);
    const float_dyadic_cellt c_ninf =
      make_float_prefix_cell(f32, ninf32.pack(), 32);
    const float_dyadic_cellt c_nan =
      make_float_prefix_cell(f32, nan32.pack(), 32);

    const float_boundt b1 =
      compute_binary_math_bounds(dyadic_binary_math_opt::HYPOT, c_pinf, c_nan);
    REQUIRE(b1.kind == float_boundt::kindt::EXACT_BITS);
    REQUIRE(b1.lo.pack() == pinf32.pack());

    const float_boundt b2 =
      compute_binary_math_bounds(dyadic_binary_math_opt::HYPOT, c_nan, c_ninf);
    REQUIRE(b2.kind == float_boundt::kindt::EXACT_BITS);
    REQUIRE(b2.lo.pack() == pinf32.pack());
  }

  // atan2f across all 4 quadrants + (+-0.0f, -1.0f) branch cut.
  {
    const float_dyadic_cellt c_pzero =
      make_float_prefix_cell(f32, mk32(0.0f).pack(), 32);
    const float_dyadic_cellt c_nzero =
      make_float_prefix_cell(f32, mk32(-0.0f).pack(), 32);
    const float_dyadic_cellt c_m1 =
      make_float_dyadic_cell(f32, mk32(-1.0f).pack(), 4);

    const float_boundt b_cut_pos =
      compute_binary_math_bounds(dyadic_binary_math_opt::ATAN2, c_pzero, c_m1);
    REQUIRE(!b_cut_pos.excludes_witness(mk32(std::atan2(0.0f, -1.0f))));

    const float_boundt b_cut_neg =
      compute_binary_math_bounds(dyadic_binary_math_opt::ATAN2, c_nzero, c_m1);
    REQUIRE(!b_cut_neg.excludes_witness(mk32(std::atan2(-0.0f, -1.0f))));

    const std::vector<float> quad_vals = {0.75f, -0.75f, 1.5f, -1.5f};
    for(const float y : quad_vals)
    {
      for(const float x : quad_vals)
      {
        const float_dyadic_cellt cy =
          make_float_ladder_cell(f32, mk32(y).pack(), false, 1);
        const float_dyadic_cellt cx =
          make_float_ladder_cell(f32, mk32(x).pack(), false, 1);
        const float_boundt b =
          compute_binary_math_bounds(dyadic_binary_math_opt::ATAN2, cy, cx);
        REQUIRE(!b.excludes_witness(mk32(std::atan2(y, x))));
      }
    }
  }
}

TEST_CASE(
  "Congruence cache and activation-literal reclamation",
  "[core][solvers][refinement][dyadic]")
{
  const floatbv_typet f32 = ieee_float_spect::single_precision().to_type();
  const auto rm = ieee_floatt::rounding_mode_expr(ieee_floatt::ROUND_TO_EVEN);
  const auto fconst = [&](float v)
  {
    ieee_float_valuet iv(f32);
    iv.from_float(v);
    return iv.to_expr();
  };

  SECTION("Commutative structural sharing shares single approximationt")
  {
    std::ostringstream oss;
    stream_message_handlert msg_handler(oss);
    msg_handler.set_verbosity(10);

    satcheckt satcheck(msg_handler);
    bv_refinementt::infot info;
    info.ns = &empty_namespace;
    info.prop = &satcheck;
    info.message_handler = &msg_handler;
    info.refine_arrays = true;
    info.refine_arithmetic = true;
    info.refine_dyadic = true;

    bv_refinementt solver(info);

    const symbol_exprt a("a", f32);
    const symbol_exprt b("b", f32);
    const symbol_exprt c("c", f32);

    const ieee_float_op_exprt add_ab(a, ID_floatbv_plus, b, rm);
    const ieee_float_op_exprt add_ba(b, ID_floatbv_plus, a, rm);
    const floatbv_fma_exprt fma_abc(a, b, c, rm);
    const floatbv_fma_exprt fma_bac(b, a, c, rm);

    const exprt prop_expr =
      and_exprt(equal_exprt(add_ab, add_ba), equal_exprt(fma_abc, fma_bac));
    const exprt h = solver.handle(not_exprt(prop_expr));

    REQUIRE(solver(h) == decision_proceduret::resultt::D_UNSATISFIABLE);

    const std::string log_str = oss.str();
    REQUIRE(
      log_str.find(
        "Dyadic MRA ops: int=0, float=2, math=0, total_cells=0, max_depth=0, "
        "pure_dyadic=2, circuit_fallback=0, congruence_hits=2") !=
      std::string::npos);
  }

  SECTION("Congruence closure disabled via dyadic_congruence=false")
  {
    std::ostringstream oss;
    stream_message_handlert msg_handler(oss);
    msg_handler.set_verbosity(10);

    satcheckt satcheck(msg_handler);
    bv_refinementt::infot info;
    info.ns = &empty_namespace;
    info.prop = &satcheck;
    info.message_handler = &msg_handler;
    info.refine_arrays = true;
    info.refine_arithmetic = true;
    info.refine_dyadic = true;
    info.dyadic_congruence = false;

    bv_refinementt solver(info);

    const symbol_exprt a("a", f32);
    const symbol_exprt b("b", f32);

    const ieee_float_op_exprt add_ab(a, ID_floatbv_plus, b, rm);
    const ieee_float_op_exprt add_ba(b, ID_floatbv_plus, a, rm);

    const exprt h = solver.handle(not_exprt(equal_exprt(add_ab, add_ba)));

    REQUIRE(solver(h) == decision_proceduret::resultt::D_UNSATISFIABLE);

    const std::string log_str = oss.str();
    REQUIRE(
      log_str.find("Dyadic MRA ops: int=0, float=2") != std::string::npos);
    REQUIRE(log_str.find("congruence_hits=0") != std::string::npos);
  }

  SECTION("Activation-literal reclamation after max_dyadic_splits=2 fallback")
  {
    std::ostringstream oss;
    stream_message_handlert msg_handler(oss);
    msg_handler.set_verbosity(10);

    satcheckt satcheck(msg_handler);
    bv_refinementt::infot info;
    info.ns = &empty_namespace;
    info.prop = &satcheck;
    info.message_handler = &msg_handler;
    info.refine_arrays = true;
    info.refine_arithmetic = true;
    info.refine_dyadic = true;
    info.max_dyadic_splits = 2;
    info.max_dyadic_splits_explicit = true;

    bv_refinementt solver(info);

    const signedbv_typet s16(16);
    const symbol_exprt i("i", s16);
    const symbol_exprt j("j", s16);
    solver << binary_relation_exprt(i, ID_ge, from_integer(1, s16));
    solver << binary_relation_exprt(i, ID_le, from_integer(180, s16));
    solver << binary_relation_exprt(j, ID_ge, from_integer(1, s16));
    solver << binary_relation_exprt(j, ID_le, from_integer(180, s16));

    const mult_exprt prod(i, j);
    const exprt h_sat =
      solver.handle(equal_exprt(prod, from_integer(17 * 19, s16)));
    const exprt h_sat2 =
      solver.handle(equal_exprt(prod, from_integer(41 * 43, s16)));
    const exprt h_unsat =
      solver.handle(binary_relation_exprt(prod, ID_lt, from_integer(1, s16)));

    const symbol_exprt x("x", f32);
    const symbol_exprt y("y", f32);
    solver << binary_relation_exprt(x, ID_ge, fconst(1.0f));
    solver << binary_relation_exprt(x, ID_le, fconst(3.0f));
    solver << binary_relation_exprt(y, ID_ge, fconst(1.0f));
    solver << binary_relation_exprt(y, ID_le, fconst(3.0f));

    const ieee_float_op_exprt fprod(x, ID_floatbv_mult, y, rm);
    const exprt h_fsat =
      solver.handle(equal_exprt(fprod, fconst(2.25f * 1.5f)));
    const exprt h_funsat =
      solver.handle(binary_relation_exprt(fprod, ID_gt, fconst(9.1f)));

    REQUIRE(solver(h_sat) == decision_proceduret::resultt::D_SATISFIABLE);
    REQUIRE(solver(h_sat2) == decision_proceduret::resultt::D_SATISFIABLE);
    REQUIRE(solver(h_unsat) == decision_proceduret::resultt::D_UNSATISFIABLE);
    REQUIRE(solver(h_fsat) == decision_proceduret::resultt::D_SATISFIABLE);
    REQUIRE(solver(h_funsat) == decision_proceduret::resultt::D_UNSATISFIABLE);
    REQUIRE(oss.str().find("circuit_fallback=2") != std::string::npos);
  }
}

TEST_CASE(
  "IEEE-754 exact sqrt vs libm ULP tolerance and linear ablation",
  "[core][solvers][refinement][dyadic]")
{
  const ieee_float_spect f32 = ieee_float_spect::single_precision();
  const auto mk32_bits = [&](std::uint32_t bits)
  {
    ieee_float_valuet iv(f32);
    iv.unpack(mp_integer(bits));
    return iv;
  };
  const auto mk32 = [&](float v)
  {
    ieee_float_valuet iv(f32);
    iv.from_float(v);
    return iv;
  };

  // Near pi/2 (0x3fc90fdb = 1.5707964f): CR-libm tanf = -22877332.0f,
  // while glibc 2.39 tanf = -22877334.0f (1 ULP away).
  const float_dyadic_cellt c_tan_point =
    make_float_dyadic_cell(f32, mp_integer(0x3fc90fdbu), f32.f);
  const ieee_float_valuet cr_tan = mk32(-22877332.0f);
  const ieee_float_valuet glibc_tan = mk32(-22877334.0f);

  const float_boundt tan_default =
    compute_unary_math_bounds(dyadic_math_opt::TAN, c_tan_point);
  REQUIRE(tan_default.kind == float_boundt::kindt::INTERVAL);
  REQUIRE(!tan_default.excludes_witness(cr_tan));
  REQUIRE(!tan_default.excludes_witness(glibc_tan));

  const float_boundt tan_cr =
    compute_unary_math_bounds(dyadic_math_opt::TAN, c_tan_point, 0);
  REQUIRE(tan_cr.kind == float_boundt::kindt::EXACT_BITS);
  REQUIRE(tan_cr.lo.pack() == cr_tan.pack());
  REQUIRE(!tan_cr.excludes_witness(cr_tan));
  REQUIRE(tan_cr.excludes_witness(glibc_tan));

  // IEEE-754 sqrt remains EXACT_BITS even with large libm_ulp tolerance.
  const float_dyadic_cellt c_sqrt2 =
    make_float_dyadic_cell(f32, mk32_bits(0x40000000u).pack(), f32.f);
  const float_boundt b_sqrt =
    compute_unary_math_bounds(dyadic_math_opt::SQRT, c_sqrt2, 4);
  REQUIRE(b_sqrt.kind == float_boundt::kindt::EXACT_BITS);
  REQUIRE(b_sqrt.lo.pack() == mk32(std::sqrt(2.0f)).pack());

  // Subnormal sign preservation under ULP widening across 0.
  {
    const float_dyadic_cellt c_pos_sub =
      make_float_dyadic_cell(f32, mp_integer(0x00000001u), f32.f);
    const float_boundt b_pos_sub =
      compute_unary_math_bounds(dyadic_math_opt::SIN, c_pos_sub);
    REQUIRE(b_pos_sub.lo >= mk32(0.0f));

    const float_dyadic_cellt c_neg_sub =
      make_float_dyadic_cell(f32, mp_integer(0x80000001u), f32.f);
    const float_boundt b_neg_sub =
      compute_unary_math_bounds(dyadic_math_opt::SIN, c_neg_sub);
    REQUIRE(b_neg_sub.hi <= mk32(0.0f));
  }

  // enable_linear = false disables 1st-order shift-and-add linear envelopes.
  for(const dyadic_math_opt op : {dyadic_math_opt::EXP, dyadic_math_opt::SIN})
  {
    const float_dyadic_cellt cell =
      make_float_dyadic_cell(f32, mk32(0.5f).pack(), 8);
    const float_boundt with_lin = compute_unary_math_bounds(op, cell, 2, true);
    const float_boundt no_lin = compute_unary_math_bounds(op, cell, 2, false);
    REQUIRE(with_lin.kind == float_boundt::kindt::INTERVAL);
    REQUIRE(with_lin.linear.active);
    REQUIRE(no_lin.kind == float_boundt::kindt::INTERVAL);
    REQUIRE(!no_lin.linear.active);
  }
}

TEST_CASE(
  "Host IEEE-754 division rounds subnormal dividends correctly",
  "[core][solvers][refinement][dyadic]")
{
  // Exact (representable) value v in format spec.
  const auto mk = [](const ieee_float_spect &spec, double v)
  {
    ieee_floatt x(
      ieee_float_spect::double_precision(), ieee_floatt::ROUND_TO_EVEN);
    x.from_double(v);
    x.change_spec(spec);
    ieee_floatt back = x;
    back.change_spec(ieee_float_spect::double_precision());
    REQUIRE(back.to_double() == v); // v is representable in spec
    return static_cast<ieee_float_valuet>(x);
  };

  const auto div = [](
                     const ieee_float_valuet &a,
                     const ieee_float_valuet &b,
                     ieee_floatt::rounding_modet rm)
  { return ieee_float_eval_div(a, b, rm); };

  const ieee_floatt::rounding_modet rne = ieee_floatt::ROUND_TO_EVEN;

  SECTION("The cases of regression/cbmc/Float-div-subnormal")
  {
    const ieee_float_spect f32 = ieee_float_spect::single_precision();
    const ieee_float_spect f64 = ieee_float_spect::double_precision();
    const ieee_float_spect narrow(23, 4); // __CPROVER_floatbv[28][23]
    const ieee_float_spect f2(2, 4);      // __CPROVER_floatbv[7][2]
    const ieee_float_spect f8(8, 5);      // __CPROVER_floatbv[14][8]

    struct caset
    {
      ieee_float_spect spec;
      double a, b, expected;
      ieee_floatt::rounding_modet rm;
    };
    const std::vector<caset> cases = {
      {f32, 0x1p-149, 0x3p-149, 0x1.555556p-2, rne},
      {f32, 0x7p-149, 0x4p-149, 0x1.cp+0, rne},
      {f32, 0x1p-127, 2.0, 0x1p-128, rne},
      {f32, 0x1p-149, 0x1.8p-126, 0x1.555556p-24, rne},
      {narrow, 0x1p-29, 0x1p-6, 0x1p-23, rne},
      {f2, 0x1p-8, 0x1.8p-6, 0x1.4p-3, rne},
      {f8, 0x1p-22, 0x1.c6p-14, 0x1.21p-9, rne},
      {f64, 0x1p-1074, 0x3p-1074, 0x1.5555555555555p-2, rne},
      {f32,
       0x1p-149,
       0x1.8p-126,
       0x1.555554p-24,
       ieee_floatt::ROUND_TO_MINUS_INF}};

    for(const auto &c : cases)
    {
      const ieee_float_valuet r = div(mk(c.spec, c.a), mk(c.spec, c.b), c.rm);
      INFO("a=" << c.a << " b=" << c.b << " f=" << c.spec.f);
      REQUIRE(r.pack() == mk(c.spec, c.expected).pack());
    }
  }

  SECTION("Agrees with float_utilst::div across specials and rounding modes")
  {
    console_message_handlert message_handler;
    message_handler.set_verbosity(0);

    for(const ieee_float_spect &spec :
        {ieee_float_spect(2, 4),
         ieee_float_spect(8, 5),
         ieee_float_spect::single_precision()})
    {
      const int bias = numeric_cast_v<int>(spec.bias());
      const double min_sub = std::ldexp(1.0, -(int)spec.f - bias + 1);
      const double min_normal = std::ldexp(1.0, -bias + 1);
      std::vector<ieee_float_valuet> vals = {
        mk(spec, 0.0),
        mk(spec, -0.0),
        mk(spec, 1.0),
        mk(spec, -1.5),
        mk(spec, 3.0),
        mk(spec, min_sub),
        mk(spec, -3 * min_sub),
        mk(spec, min_normal),
        mk(spec, -1.5 * min_normal),
        mk(spec, min_normal - min_sub),
        ieee_float_valuet::plus_infinity(spec),
        ieee_float_valuet::minus_infinity(spec),
        ieee_float_valuet::NaN(spec)};
      vals.emplace_back(spec);
      vals.back().make_fltmax();

      for(const ieee_floatt::rounding_modet rm :
          {ieee_floatt::ROUND_TO_EVEN,
           ieee_floatt::ROUND_TO_MINUS_INF,
           ieee_floatt::ROUND_TO_PLUS_INF,
           ieee_floatt::ROUND_TO_ZERO})
      {
        for(const auto &a : vals)
        {
          for(const auto &b : vals)
          {
            satcheckt sat(message_handler);
            float_utilst fu(sat);
            fu.spec = spec;
            fu.rounding_mode_bits.set(rm);
            const bvt res_bv =
              fu.div(fu.build_constant(a), fu.build_constant(b));
            REQUIRE(sat.prop_solve() == propt::resultt::P_SATISFIABLE);
            const ieee_float_valuet hw = fu.get(res_bv);
            const ieee_float_valuet host = div(a, b, rm);
            INFO(
              "f=" << spec.f << " rm=" << static_cast<int>(rm) << " a=" << a
                   << " b=" << b);
            if(hw.is_NaN())
              REQUIRE(host.is_NaN());
            else
              REQUIRE(host.pack() == hw.pack());
          }
        }
      }
    }
  }

  SECTION("Agrees with the host FPU on random binary32 operands")
  {
    std::mt19937 gen(4711);
    std::uniform_int_distribution<std::uint32_t> bits;
    const ieee_float_spect f32 = ieee_float_spect::single_precision();
    for(int i = 0; i < 20000; ++i)
    {
      // Bias towards subnormal dividends: clear the exponent half the time.
      std::uint32_t ua = bits(gen), ub = bits(gen);
      if(i % 2 == 0)
        ua &= 0x807fffffu;
      if(i % 7 == 0)
        ub &= 0x807fffffu;
      ieee_float_valuet a(f32), b(f32);
      a.unpack(ua);
      b.unpack(ub);
      const float hw = a.to_float() / b.to_float();
      ieee_float_valuet expected(f32);
      expected.from_float(hw);
      const ieee_float_valuet host = div(a, b, rne);
      INFO("a=" << a << " b=" << b);
      if(expected.is_NaN())
        REQUIRE(host.is_NaN());
      else
        REQUIRE(host.pack() == expected.pack());
    }
  }
}

TEST_CASE(
  "Math enclosures just above the largest finite value include it",
  "[core][solvers][refinement][dyadic]")
{
  // hypot(max, y) with y = sqrt(1.5 * ulp(max) * max) is max + 0.75 ulp: above
  // the round-to-nearest overflow threshold, but a libm with an error of 1 or 2
  // ULPs may still return max.
  const ieee_float_spect f32 = ieee_float_spect::single_precision();
  const ieee_float_spect f64 = ieee_float_spect::double_precision();

  ieee_float_valuet y32(f32), y64(f64);
  y32.from_float(std::ldexp(std::sqrt(1.5f), 116));
  y64.from_double(std::ldexp(std::sqrt(3.0), 997));

  for(const ieee_float_valuet &y : {y32, y64})
  {
    const ieee_float_spect spec = y.spec;
    const ieee_float_valuet max = ieee_float_valuet::fltmax(spec);
    const auto point = [&](const ieee_float_valuet &v)
    { return make_float_dyadic_cell(spec, v.pack(), spec.f); };
    INFO("f=" << spec.f);

    const float_boundt b = compute_binary_math_bounds(
      dyadic_binary_math_opt::HYPOT, point(max), point(y), 2);
    REQUIRE(!b.excludes_witness(max));
    REQUIRE(!b.excludes_witness(ieee_float_valuet::plus_infinity(spec)));

    // infinite operands still give exactly +infinity
    const float_boundt b_inf = compute_binary_math_bounds(
      dyadic_binary_math_opt::HYPOT,
      point(ieee_float_valuet::plus_infinity(spec)),
      point(y),
      2);
    REQUIRE(b_inf.excludes_witness(max));
  }
}
