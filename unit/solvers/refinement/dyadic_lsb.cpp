/*******************************************************************\

Module: Unit tests for LSB-exact cells of --dyadic-lsb-cells

Author: CBMC Contributors

\*******************************************************************/

/// \file
/// Unit tests for the LSB slice lemma of integer multiplication
/// (src/solvers/refinement/dyadic_lsb.cpp).

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/cout_message.h>
#include <util/std_expr.h>

#include <solvers/flattening/bv_utils.h>
#include <solvers/refinement/bv_refinement.h>
#include <solvers/refinement/dyadic_interval.h>
#include <solvers/refinement/dyadic_lsb.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

#include <random>

namespace
{
mp_integer power2(std::size_t n)
{
  return power(mp_integer(2), n);
}

mp_integer read_bits(const propt &prop, const bvt &bv, std::size_t n)
{
  mp_integer v = 0;
  for(std::size_t i = n; i-- > 0;)
  {
    v *= 2;
    const tvt t = prop.l_get(bv[i]);
    REQUIRE(t.is_known());
    if(t.is_true())
      v += 1;
  }
  return v;
}

bvt bits_as_assumptions(const bvt &vars, const mp_integer &raw)
{
  bvt assumptions;
  mp_integer x = raw;
  for(const literalt &l : vars)
  {
    assumptions.push_back((x % 2) == 1 ? l : !l);
    x /= 2;
  }
  return assumptions;
}

mp_integer random_raw(std::mt19937_64 &rng, std::size_t width)
{
  mp_integer v = 0;
  for(std::size_t i = 0; i < width; ++i)
    v = v * 2 + (rng() & 1);
  return v;
}
} // namespace

TEST_CASE(
  "dyadic_lsb: slice lemma agrees with the low bits of the product (random)",
  "[core][solvers][refinement][dyadic_lsb]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);
  std::mt19937_64 rng(0x15bce11);

  for(int iter = 0; iter < 400; ++iter)
  {
    const std::size_t w = 8 + rng() % 57; // 8..64
    const std::size_t k = 1 + rng() % w;  // 1..w
    const bool is_signed = (rng() & 1) != 0;

    // operand values: mathematical values (signed or unsigned), packed
    const mp_integer raw0 = random_raw(rng, w);
    const mp_integer raw1 = random_raw(rng, w);
    const mp_integer x0 = unpack_int_value(raw0, w, is_signed);
    const mp_integer x1 = unpack_int_value(raw1, w, is_signed);
    const mp_integer expected = pack_int_value(x0 * x1, k);
    // the w-bit product as the host's exact evaluator sees it
    const mp_integer full_raw =
      eval_int_exact_raw(ID_mult, raw0, raw1, w, is_signed);
    REQUIRE(pack_int_value(full_raw, k) == expected);

    satcheck_no_simplifiert sat(message_handler);
    bv_utilst bu(sat);
    const bvt op0 = sat.new_variables(w);
    const bvt op1 = sat.new_variables(w);
    const bvt result = sat.new_variables(w);
    add_lsb_product_lemma(bu, op0, op1, result, k);

    bvt assumptions = bits_as_assumptions(op0, raw0);
    const bvt a1 = bits_as_assumptions(op1, raw1);
    assumptions.insert(assumptions.end(), a1.begin(), a1.end());
    REQUIRE(sat.prop_solve(assumptions) == propt::resultt::P_SATISFIABLE);
    INFO(
      "w=" << w << " k=" << k << " signed=" << is_signed << " x0=" << x0
           << " x1=" << x1);
    REQUIRE(read_bits(sat, result, k) == expected);

    // the lemma must not exclude the exact product: forcing the full result
    // to the exact w-bit product stays satisfiable
    const bvt ar = bits_as_assumptions(result, full_raw);
    assumptions.insert(assumptions.end(), ar.begin(), ar.end());
    REQUIRE(sat.prop_solve(assumptions) == propt::resultt::P_SATISFIABLE);

    // and it excludes a result that differs in bit k-1
    bvt wrong = bits_as_assumptions(op0, raw0);
    wrong.insert(wrong.end(), a1.begin(), a1.end());
    const bvt flip = bits_as_assumptions(
      bvt{result[k - 1]}, ((expected / power2(k - 1)) % 2 == 1) ? 0 : 1);
    wrong.insert(wrong.end(), flip.begin(), flip.end());
    REQUIRE(sat.prop_solve(wrong) == propt::resultt::P_UNSATISFIABLE);
  }
}

TEST_CASE(
  "dyadic_lsb: exhaustive slice lemma check at width 8",
  "[core][solvers][refinement][dyadic_lsb]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);
  const std::size_t w = 8;

  for(std::size_t k = 1; k <= w; ++k)
  {
    satcheck_no_simplifiert sat(message_handler);
    bv_utilst bu(sat);
    const bvt op0 = sat.new_variables(w);
    const bvt op1 = sat.new_variables(w);
    const bvt result = sat.new_variables(w);
    add_lsb_product_lemma(bu, op0, op1, result, k);

    std::size_t mismatches = 0;
    for(unsigned u0 = 0; u0 < 256; ++u0)
    {
      bvt a0 = bits_as_assumptions(op0, u0);
      for(unsigned u1 = 0; u1 < 256; ++u1)
      {
        bvt assumptions = a0;
        const bvt a1 = bits_as_assumptions(op1, u1);
        assumptions.insert(assumptions.end(), a1.begin(), a1.end());
        if(sat.prop_solve(assumptions) != propt::resultt::P_SATISFIABLE)
        {
          ++mismatches;
          continue;
        }
        const mp_integer got = read_bits(sat, result, k);
        // unsigned and signed (two's complement) views of the operands
        const mp_integer expected_u = pack_int_value(mp_integer(u0 * u1), k);
        const mp_integer s0 = unpack_int_value(u0, w, true);
        const mp_integer s1 = unpack_int_value(u1, w, true);
        const mp_integer expected_s = pack_int_value(s0 * s1, k);
        if(got != expected_u || got != expected_s)
          ++mismatches;
      }
    }
    INFO("k=" << k);
    REQUIRE(mismatches == 0);
  }
}

TEST_CASE(
  "dyadic_lsb: lowest differing bit and k schedule",
  "[core][solvers][refinement][dyadic_lsb]")
{
  REQUIRE(!lowest_differing_bit(5, 5, 8).has_value());
  REQUIRE(lowest_differing_bit(4, 5, 8) == std::size_t{0});
  REQUIRE(lowest_differing_bit(0, 128, 8) == std::size_t{7});
  // bits at or above the width are ignored
  REQUIRE(!lowest_differing_bit(0, 256, 8).has_value());

  // first contact: route iff below w/2; k starts at 4 and covers the bit
  REQUIRE(next_lsb_slice_width(0, 0, 32) == 4);
  REQUIRE(next_lsb_slice_width(0, 4, 32) == 8);
  REQUIRE(next_lsb_slice_width(0, 15, 32) == 16);
  REQUIRE(next_lsb_slice_width(0, 16, 32) == 0);
  // re-hit: double, window 2k
  REQUIRE(next_lsb_slice_width(4, 4, 32) == 8);
  REQUIRE(next_lsb_slice_width(4, 7, 32) == 8);
  REQUIRE(next_lsb_slice_width(4, 8, 32) == 0);
  REQUIRE(next_lsb_slice_width(8, 9, 32) == 16);
  REQUIRE(next_lsb_slice_width(16, 20, 32) == 32);
  // small and odd widths are capped at w
  REQUIRE(next_lsb_slice_width(0, 0, 1) == 1);
  REQUIRE(next_lsb_slice_width(0, 0, 3) == 3);
  REQUIRE(next_lsb_slice_width(8, 9, 12) == 12);

  // properties over all small arguments
  for(std::size_t w = 1; w <= 70; ++w)
    for(std::size_t cur = 0; cur < w; ++cur)
      for(std::size_t d = 0; d < w; ++d)
      {
        const std::size_t k = next_lsb_slice_width(cur, d, w);
        if(k != 0)
        {
          REQUIRE(k > cur);
          REQUIRE(k > d);
          REQUIRE(k <= w);
        }
      }
}

TEST_CASE(
  "dyadic_lsb: bv_refinementt with dyadic_lsb_cells",
  "[core][solvers][refinement][dyadic_lsb]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  for(const bool is_signed : {false, true})
  {
    const typet t =
      is_signed ? typet(signedbv_typet(32)) : typet(unsignedbv_typet(32));
    const symbol_exprt a("a", t);
    const symbol_exprt b("b", t);
    const exprt mask = from_integer(0xFF, t);
    const exprt lhs = bitand_exprt(mult_exprt(a, b), mask);
    const exprt rhs = bitand_exprt(
      mult_exprt(bitand_exprt(a, mask), bitand_exprt(b, mask)), mask);

    {
      satcheck_no_simplifiert sat(message_handler);
      bv_refinementt::infot info;
      info.ns = &empty_namespace;
      info.prop = &sat;
      info.message_handler = &message_handler;
      info.refine_dyadic = true;
      info.dyadic_lsb_cells = true;
      bv_refinementt solver(info);
      solver << not_exprt(equal_exprt(lhs, rhs));
      REQUIRE(solver() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
    {
      // mutant: 0x1FF on one side must be satisfiable, and the model must
      // be a real counterexample
      satcheck_no_simplifiert sat(message_handler);
      bv_refinementt::infot info;
      info.ns = &empty_namespace;
      info.prop = &sat;
      info.message_handler = &message_handler;
      info.refine_dyadic = true;
      info.dyadic_lsb_cells = true;
      bv_refinementt solver(info);
      const exprt mask9 = from_integer(0x1FF, t);
      const exprt lhs9 = bitand_exprt(mult_exprt(a, b), mask9);
      solver << not_exprt(equal_exprt(lhs9, rhs));
      REQUIRE(solver() == decision_proceduret::resultt::D_SATISFIABLE);
      const auto va =
        numeric_cast_v<mp_integer>(to_constant_expr(solver.get(a)));
      const auto vb =
        numeric_cast_v<mp_integer>(to_constant_expr(solver.get(b)));
      const mp_integer p = pack_int_value(va * vb, 32);
      const mp_integer l9 = pack_int_value(p, 9);
      const mp_integer r8 =
        pack_int_value(pack_int_value(va, 8) * pack_int_value(vb, 8), 8);
      REQUIRE(l9 != r8);
    }
  }
}
