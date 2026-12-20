/*******************************************************************\

Module: Dyadic Refinement: IEEE Class Lemmas

Author: CBMC Contributors

\*******************************************************************/

/// \file
/// Exact IEEE 754 class and sign lemmas (`--dyadic-class-lemmas`).
///
/// Notation: a, b operands (for minus, b is the operand with its sign bit
/// flipped, as float_utilst::add_sub does), r the result; NaN/inf/zero the
/// float_utilst class literals; fin = not NaN and not inf; s the sign bit;
/// |x| the w-1 low bits (exponent and fraction), which order non-NaN
/// magnitudes as unsigned integers. RD/RU/RZ are the float_utilst
/// rounding-mode literals (rm == 1, 2, 3). Every rule below is asserted as
/// `valid(rm) -> rule`, where valid(rm) means rm is in 0..4: for other
/// values float_utilst's rounding logic is not IEEE (it may even perturb
/// exact results, e.g. 0 + b != b), and nothing is asserted. Rules emitted:
///
/// plus/minus:
///   A1  NaN(r) <-> NaN(a) | NaN(b) | (inf(a) & inf(b) & s_a != s_b)
///   A2  inf(a) & !NaN(r) -> inf(r) & s_r == s_a          (same for b)
///   A3  zero(a) & !zero(b) & !NaN(b) -> r == b  (bitwise; same for b, a)
///   A4  !NaN(a) & !NaN(b) & s_a == s_b -> s_r == s_a
///   A5  fin(a) & fin(b) & s_a != s_b & |a| == |b| -> zero(r) & s_r == RD
///       (covers (+0) + (-0) and x + (-x))
///   A6  !NaN(a) & !NaN(b) & s_a != s_b & |a| > |b| -> s_r == s_a & !zero(r)
///       (same for b)
///   A7  zero(r) -> (zero(a) & zero(b)) | (s_a != s_b & |a| == |b|)
///       (a non-zero exact sum is a multiple of the least subnormal, so it
///       never rounds to zero)
///   A8  zero(a) & zero(b) & s_a == s_b -> zero(r)
///   O   fin(a) & fin(b) & (RZ | RD & !s_r | RU & s_r) -> !inf(r)
///       (directed rounding towards zero never overflows to infinity)
///
/// mult:
///   M1  NaN(r) <-> NaN(a) | NaN(b) | zero(a) & inf(b) | inf(a) & zero(b)
///   M2  !NaN(r) -> s_r == s_a ^ s_b
///   M3  !NaN(r) & (inf(a) | inf(b)) -> inf(r)
///   M4  !NaN(r) & (zero(a) | zero(b)) -> zero(r)
///   O   fin(a) & fin(b) & (RZ | RD & !s_r | RU & s_r) -> !inf(r)
///   U   fin(a) & fin(b) & !zero(a) & !zero(b) & (RU & !s_r | RD & s_r)
///       -> !zero(r)  (directed rounding away from zero never underflows to 0)
///
/// div:
///   D1  NaN(r) <-> NaN(a) | NaN(b) | zero(a) & zero(b) | inf(a) & inf(b)
///   D2  !NaN(r) -> s_r == s_a ^ s_b
///   D3  !NaN(r) & (inf(a) | zero(b)) -> inf(r)
///   D4  !NaN(r) & (zero(a) | inf(b)) -> zero(r)
///   O   fin(a) & !zero(b) & !NaN(b) & (RZ | RD & !s_r | RU & s_r) -> !inf(r)
///   U   fin(a) & !zero(a) & fin(b) & !zero(b) & (RU & !s_r | RD & s_r)
///       -> !zero(r)

#include "float_class_lemmas.h"

#include <util/ieee_float.h>
#include <util/irep_ids.h>

#include <solvers/flattening/bv_utils.h>
#include <solvers/floatbv/float_utils.h>

namespace
{
struct classest
{
  literalt nan, inf, zero, sign, fin;
};

classest classify(float_utilst &fu, propt &prop, const bvt &x)
{
  classest c;
  c.nan = fu.is_NaN(x);
  c.inf = fu.is_infinity(x);
  c.zero = fu.is_zero(x);
  c.sign = float_utilst::sign_bit(x);
  c.fin = prop.land(!c.nan, !c.inf);
  return c;
}

bvt magnitude(const bvt &x)
{
  return bvt(x.begin(), x.end() - 1);
}
} // namespace

std::vector<literalt> float_class_lemmas(
  propt &prop,
  const ieee_float_spect &spec,
  const irep_idt &op_id,
  const bvt &op0,
  const bvt &op1,
  const bvt &rm,
  const bvt &result)
{
  std::vector<literalt> lemmas;
  const bool is_add = op_id == ID_floatbv_plus || op_id == ID_floatbv_minus;
  const bool is_mult = op_id == ID_floatbv_mult;
  const bool is_div = op_id == ID_floatbv_div;
  if(!is_add && !is_mult && !is_div)
    return lemmas;
  PRECONDITION(op0.size() == spec.width());
  PRECONDITION(op1.size() == spec.width());
  PRECONDITION(result.size() == spec.width());

  float_utilst fu(prop);
  fu.spec = spec;
  bv_utilst bv_utils(prop);
  if(!rm.empty())
    fu.set_rounding_mode(rm);
  const literalt rd = fu.rounding_mode_bits.round_to_minus_inf;
  const literalt ru = fu.rounding_mode_bits.round_to_plus_inf;
  const literalt rz = fu.rounding_mode_bits.round_to_zero;

  bvt b = op1;
  if(op_id == ID_floatbv_minus)
    b.back() = !b.back();
  const bvt &a = op0;

  const classest A = classify(fu, prop, a);
  const classest B = classify(fu, prop, b);
  const classest R = classify(fu, prop, result);

  // float_utilst rounds inexactly (even exact results) for rounding-mode
  // values outside 0..4, so every lemma is conditioned on a valid mode
  const literalt valid_rm = rm.empty()
                              ? const_literal(true)
                              : prop.lor(
                                  {fu.rounding_mode_bits.round_to_even,
                                   rd,
                                   ru,
                                   rz,
                                   fu.rounding_mode_bits.round_to_away});
  const auto add = [&](literalt l)
  { lemmas.push_back(prop.limplies(valid_rm, l)); };
  const auto implies = [&](literalt p, literalt q)
  { add(prop.limplies(p, q)); };

  // O: rounding towards zero never overflows (s_r is the exact sign for
  // non-NaN results of all three operations)
  const literalt toward_zero =
    prop.lor(rz, prop.lor(prop.land(rd, !R.sign), prop.land(ru, R.sign)));
  const literalt away_from_zero =
    prop.lor(prop.land(ru, !R.sign), prop.land(rd, R.sign));

  if(is_add)
  {
    const literalt sign_differ = prop.lxor(A.sign, B.sign);
    const literalt inf_inf_opp = prop.land({A.inf, B.inf, sign_differ});
    // A1
    add(prop.lequal(R.nan, prop.lor({A.nan, B.nan, inf_inf_opp})));
    // A2
    implies(
      prop.land(A.inf, !R.nan), prop.land(R.inf, prop.lequal(R.sign, A.sign)));
    implies(
      prop.land(B.inf, !R.nan), prop.land(R.inf, prop.lequal(R.sign, B.sign)));
    // A3
    implies(prop.land({A.zero, !B.zero, !B.nan}), bv_utils.equal(result, b));
    implies(prop.land({B.zero, !A.zero, !A.nan}), bv_utils.equal(result, a));
    // A4
    implies(
      prop.land({!A.nan, !B.nan, !sign_differ}), prop.lequal(R.sign, A.sign));
    // A5
    const bvt mag_a = magnitude(a), mag_b = magnitude(b);
    const literalt mag_eq = bv_utils.equal(mag_a, mag_b);
    implies(
      prop.land({A.fin, B.fin, sign_differ, mag_eq}),
      prop.land(R.zero, prop.lequal(R.sign, rd)));
    // A6
    const literalt a_gt_b = bv_utils.unsigned_less_than(mag_b, mag_a);
    const literalt b_gt_a = bv_utils.unsigned_less_than(mag_a, mag_b);
    implies(
      prop.land({!A.nan, !B.nan, sign_differ, a_gt_b}),
      prop.land(prop.lequal(R.sign, A.sign), !R.zero));
    implies(
      prop.land({!A.nan, !B.nan, sign_differ, b_gt_a}),
      prop.land(prop.lequal(R.sign, B.sign), !R.zero));
    // A7
    implies(
      R.zero,
      prop.lor(prop.land(A.zero, B.zero), prop.land(sign_differ, mag_eq)));
    // A8
    implies(prop.land({A.zero, B.zero, !sign_differ}), R.zero);
    // O
    implies(prop.land({A.fin, B.fin, toward_zero}), !R.inf);
  }
  else if(is_mult)
  {
    // M1
    add(prop.lequal(
      R.nan,
      prop.lor(
        {A.nan, B.nan, prop.land(A.zero, B.inf), prop.land(A.inf, B.zero)})));
    // M2
    implies(!R.nan, prop.lequal(R.sign, prop.lxor(A.sign, B.sign)));
    // M3
    implies(prop.land(!R.nan, prop.lor(A.inf, B.inf)), R.inf);
    // M4
    implies(prop.land(!R.nan, prop.lor(A.zero, B.zero)), R.zero);
    // O
    implies(prop.land({A.fin, B.fin, toward_zero}), !R.inf);
    // U
    implies(
      prop.land({A.fin, B.fin, !A.zero, !B.zero, away_from_zero}), !R.zero);
  }
  else
  {
    // D1
    add(prop.lequal(
      R.nan,
      prop.lor(
        {A.nan, B.nan, prop.land(A.zero, B.zero), prop.land(A.inf, B.inf)})));
    // D2
    implies(!R.nan, prop.lequal(R.sign, prop.lxor(A.sign, B.sign)));
    // D3
    implies(prop.land(!R.nan, prop.lor(A.inf, B.zero)), R.inf);
    // D4
    implies(prop.land(!R.nan, prop.lor(A.zero, B.inf)), R.zero);
    // O
    implies(prop.land({A.fin, !B.zero, !B.nan, toward_zero}), !R.inf);
    // U
    implies(
      prop.land({A.fin, !A.zero, B.fin, !B.zero, away_from_zero}), !R.zero);
  }

  return lemmas;
}
