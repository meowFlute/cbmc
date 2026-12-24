/*******************************************************************\

Module: Dyadic Multi-Resolution Interval Arithmetic

Author: CBMC Contributors

\*******************************************************************/

/// \file
/// Dyadic multi-resolution prefix cells and sound interval bounds.

#include "dyadic_interval.h"

#include <util/arith_tools.h>
#include <util/bv_arithmetic.h>
#include <util/invariant.h>

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <limits>
#include <string>
#include <unordered_map>
#include <vector>

namespace
{
mp_integer floor_div(const mp_integer &a, const mp_integer &b)
{
  PRECONDITION(b > 0);
  mp_integer q = a / b;
  if((a % b) < 0)
    --q;
  return q;
}

mp_integer abs_mp(const mp_integer &x)
{
  return x < 0 ? -x : x;
}
} // namespace

mp_integer
unpack_int_value(const mp_integer &raw, std::size_t width, bool is_signed)
{
  PRECONDITION(width > 0);
  const mp_integer mod = power(2, width);
  mp_integer v = raw % mod;
  if(v < 0)
    v += mod;
  if(is_signed && v >= power(2, width - 1))
    v -= mod;
  return v;
}

mp_integer pack_int_value(const mp_integer &val, std::size_t width)
{
  PRECONDITION(width > 0);
  const mp_integer mod = power(2, width);
  mp_integer v = val % mod;
  if(v < 0)
    v += mod;
  return v;
}

mp_integer eval_int_exact_raw(
  const irep_idt &op_id,
  const mp_integer &op0_raw,
  const mp_integer &op1_raw,
  std::size_t width,
  bool is_signed)
{
  const mp_integer x0 = unpack_int_value(op0_raw, width, is_signed);
  const mp_integer x1 = unpack_int_value(op1_raw, width, is_signed);

  if(op_id == ID_mult)
    return pack_int_value(x0 * x1, width);

  PRECONDITION(x1 != 0);
  const mp_integer min_signed = -power(2, width - 1);
  if(is_signed && x0 == min_signed && x1 == -1)
    return op_id == ID_div ? pack_int_value(min_signed, width) : mp_integer(0);

  if(op_id == ID_div)
    return pack_int_value(x0 / x1, width);
  if(op_id == ID_mod)
    return pack_int_value(x0 % x1, width);

  UNREACHABLE;
}

bool int_boundt::contains(const mp_integer &value) const
{
  switch(kind)
  {
  case kindt::EMPTY_OR_FULL:
    return true;
  case kindt::SINGLE_INTERVAL:
    return value >= lo && value <= hi;
  case kindt::WRAP_DISJUNCTION:
    return value >= lo || value <= hi;
  }
  UNREACHABLE;
}

int_dyadic_cellt make_int_dyadic_cell(
  const mp_integer &raw_value,
  std::size_t width,
  bool is_signed,
  unsigned depth)
{
  PRECONDITION(width > 0);
  PRECONDITION(depth >= 1 && depth <= width);

  const std::size_t shift = width - depth;
  const mp_integer step = power(2, shift);
  const mp_integer prefix = raw_value / step;

  mp_integer lo = prefix * step;
  mp_integer hi = (prefix + 1) * step - 1;

  if(is_signed)
  {
    const mp_integer sign_threshold = power(2, width - 1);
    const mp_integer modulus = power(2, width);
    if(lo >= sign_threshold)
    {
      lo -= modulus;
      hi -= modulus;
    }
  }

  return int_dyadic_cellt{width, is_signed, depth, prefix, lo, hi};
}

literalt encode_int_dyadic_cell(
  propt &prop,
  const bvt &bv,
  const mp_integer &raw_value,
  unsigned depth)
{
  const std::size_t width = bv.size();
  PRECONDITION(width > 0);
  PRECONDITION(depth >= 1 && depth <= width);

  const std::string bits = integer2binary(raw_value, width);
  CHECK_RETURN(bits.size() == width);

  bvt lits;
  lits.reserve(depth);
  for(std::size_t i = width - depth; i < width; ++i)
  {
    const bool bit_is_one = bits[width - 1 - i] == '1';
    lits.push_back(bit_is_one ? bv[i] : !bv[i]);
  }
  return prop.land(lits);
}

int_boundt compute_int_op_bounds(
  const irep_idt &op_id,
  const int_dyadic_cellt &c0,
  const int_dyadic_cellt &c1)
{
  PRECONDITION(c0.width == c1.width && c0.is_signed == c1.is_signed);
  const std::size_t w = c0.width;
  const bool is_signed = c0.is_signed;

  if(op_id == ID_mult)
  {
    const mp_integer p00 = c0.lo * c1.lo;
    const mp_integer p01 = c0.lo * c1.hi;
    const mp_integer p10 = c0.hi * c1.lo;
    const mp_integer p11 = c0.hi * c1.hi;

    const mp_integer min_prod = std::min({p00, p01, p10, p11});
    const mp_integer max_prod = std::max({p00, p01, p10, p11});

    const mp_integer mod = power(2, w);
    if(max_prod - min_prod >= mod - 1)
      return int_boundt{};

    const mp_integer r_min = is_signed ? -power(2, w - 1) : mp_integer(0);
    const mp_integer k_lo = floor_div(min_prod - r_min, mod);
    const mp_integer k_hi = floor_div(max_prod - r_min, mod);

    const mp_integer lo_w = min_prod - k_lo * mod;
    const mp_integer hi_w = max_prod - k_hi * mod;

    if(k_lo == k_hi)
      return int_boundt{int_boundt::kindt::SINGLE_INTERVAL, lo_w, hi_w};

    INVARIANT(
      k_hi == k_lo + 1 && lo_w > hi_w,
      "bounded-width wrapped interval spans at most one wrap boundary");
    return int_boundt{int_boundt::kindt::WRAP_DISJUNCTION, lo_w, hi_w};
  }
  else if(op_id == ID_div)
  {
    if(c1.lo <= 0 && c1.hi >= 0)
      return int_boundt{};

    const mp_integer min_signed = -power(2, w - 1);
    if(is_signed && c0.lo == min_signed && c1.lo <= -1 && c1.hi >= -1)
    {
      if(c0.depth == w && c1.depth == w)
        return int_boundt{
          int_boundt::kindt::SINGLE_INTERVAL, min_signed, min_signed};
      return int_boundt{};
    }

    const mp_integer q00 = c0.lo / c1.lo;
    const mp_integer q01 = c0.lo / c1.hi;
    const mp_integer q10 = c0.hi / c1.lo;
    const mp_integer q11 = c0.hi / c1.hi;

    return int_boundt{
      int_boundt::kindt::SINGLE_INTERVAL,
      std::min({q00, q01, q10, q11}),
      std::max({q00, q01, q10, q11})};
  }
  else if(op_id == ID_mod)
  {
    if(c1.lo <= 0 && c1.hi >= 0)
      return int_boundt{};

    const mp_integer min_signed = -power(2, w - 1);
    if(is_signed && c0.lo == min_signed && c1.lo <= -1 && c1.hi >= -1)
    {
      if(c0.depth == w && c1.depth == w)
        return int_boundt{int_boundt::kindt::SINGLE_INTERVAL, 0, 0};
      return int_boundt{};
    }

    const mp_integer q00 = c0.lo / c1.lo;
    const mp_integer q01 = c0.lo / c1.hi;
    const mp_integer q10 = c0.hi / c1.lo;
    const mp_integer q11 = c0.hi / c1.hi;

    if(q00 == q01 && q00 == q10 && q00 == q11)
    {
      const mp_integer r00 = c0.lo - q00 * c1.lo;
      const mp_integer r01 = c0.lo - q00 * c1.hi;
      const mp_integer r10 = c0.hi - q00 * c1.lo;
      const mp_integer r11 = c0.hi - q00 * c1.hi;

      return int_boundt{
        int_boundt::kindt::SINGLE_INTERVAL,
        std::min({r00, r01, r10, r11}),
        std::max({r00, r01, r10, r11})};
    }

    const mp_integer max_abs_x = std::max(abs_mp(c0.lo), abs_mp(c0.hi));
    const mp_integer max_abs_y_m1 = std::max(abs_mp(c1.lo), abs_mp(c1.hi)) - 1;
    const mp_integer bound_mag = std::min(max_abs_x, max_abs_y_m1);

    if(c0.lo >= 0)
      return int_boundt{int_boundt::kindt::SINGLE_INTERVAL, 0, bound_mag};
    return int_boundt{int_boundt::kindt::SINGLE_INTERVAL, -bound_mag, 0};
  }

  UNREACHABLE;
}

bool float_boundt::excludes_witness(const ieee_float_valuet &witness) const
{
  switch(kind)
  {
  case kindt::EXACT_NAN:
    return !witness.is_NaN() ||
           witness.pack() != ieee_float_valuet::NaN(witness.spec).pack();
  case kindt::EXACT_BITS:
    return witness.pack() != lo.pack();
  case kindt::INTERVAL:
    if(may_be_nan && witness.is_NaN())
      return false;
    return witness.is_NaN() || witness < lo || witness > hi;
  }
  UNREACHABLE;
}

bool float_boundt::excludes_unary_witness(
  const mp_integer &op0_raw,
  const ieee_float_valuet &witness) const
{
  if(excludes_witness(witness))
    return true;

  if(!linear.active)
    return false;

  if(witness.is_NaN() || witness.is_infinity() || witness.is_zero())
    return true;

  const ieee_float_spect &spec = witness.spec;
  const mp_integer frac_mod = power(2, spec.f);
  const mp_integer exp_mod = power(2, spec.e);
  const mp_integer w_raw = witness.pack();
  const bool w_sign = witness.get_sign();
  const mp_integer w_exp = (w_raw / frac_mod) % exp_mod;

  if(w_sign != linear.res_sign || w_exp != linear.res_exp)
    return true;

  const mp_integer u = op0_raw - linear.raw_base;
  if(u < 0 || u >= power(2, linear.u_bits))
    return false;

  const mp_integer m_y = w_raw % frac_mod;
  const mp_integer l_hat =
    (mp_integer(linear.q < 0 ? -linear.q : linear.q) * u) /
    power(2, linear.shift_r);
  const mp_integer diff = (linear.q > 0) ? (m_y - l_hat) : (m_y + l_hat);

  return diff < linear.c_lo || diff > linear.c_hi;
}

ieee_float_valuet ieee_float_eval_div(
  const ieee_float_valuet &lhs,
  const ieee_float_valuet &rhs,
  ieee_floatt::rounding_modet rm)
{
  PRECONDITION(lhs.spec == rhs.spec);
  const ieee_float_spect &spec = lhs.spec;

  if(
    lhs.is_NaN() || rhs.is_NaN() || (lhs.is_zero() && rhs.is_zero()) ||
    (lhs.is_infinity() && rhs.is_infinity()))
  {
    return ieee_float_valuet::NaN(spec);
  }

  const bool res_sign = lhs.get_sign() != rhs.get_sign();

  if(rhs.is_zero() || lhs.is_infinity())
  {
    return res_sign ? ieee_float_valuet::minus_infinity(spec)
                    : ieee_float_valuet::plus_infinity(spec);
  }

  if(lhs.is_zero() || rhs.is_infinity())
  {
    ieee_float_valuet z = ieee_float_valuet::zero(spec);
    z.set_sign(res_sign);
    return z;
  }

  // Both operands are finite and non-zero. get_fraction() is the integer
  // significand m with value m * 2^(exponent - spec.f), where 1 <= m and
  // m < 2^(spec.f + 1); subnormals have m < 2^spec.f.
  mp_integer num = lhs.get_fraction();
  const mp_integer den = rhs.get_fraction();
  mp_integer exp = lhs.get_exponent() - rhs.get_exponent();

  // Normalize a subnormal dividend so that the quotient has a fixed number of
  // significant bits regardless of the dividend's leading zeros.
  const mp_integer normal_min = power(2, spec.f);
  while(num < normal_min)
  {
    num *= 2;
    exp -= 1;
  }

  // With 2^spec.f <= num < 2^(spec.f + 1) and 1 <= den < 2^(spec.f + 1),
  // num * 2^shift / den >= 2^(spec.f + 2): the quotient carries at least
  // spec.f + 3 significant bits, i.e. the significand plus guard and round
  // bits. Bit 0 then sits strictly below the round bit, so setting it when the
  // remainder is non-zero records the sticky bit without changing guard or
  // round; build() rounds the rest (including any subnormal shift).
  const std::size_t shift = spec.f + 3;
  num *= power(2, shift);
  mp_integer q = num / den;
  if(num % den != 0 && q % 2 == 0)
    q += 1;

  if(res_sign)
    q.negate();

  ieee_floatt res(spec, rm);
  res.build(q, exp - mp_integer(shift));
  return res;
}

ieee_float_valuet ieee_float_eval_fma(
  const ieee_float_valuet &a,
  const ieee_float_valuet &b,
  const ieee_float_valuet &c,
  ieee_floatt::rounding_modet rm)
{
  PRECONDITION(a.spec == b.spec && a.spec == c.spec);
  const ieee_float_spect &spec = a.spec;

  if(a.is_NaN() || b.is_NaN() || c.is_NaN())
    return ieee_float_valuet::NaN(spec);

  if((a.is_infinity() && b.is_zero()) || (a.is_zero() && b.is_infinity()))
    return ieee_float_valuet::NaN(spec);

  const bool prod_sign = a.get_sign() != b.get_sign();
  const bool prod_inf = a.is_infinity() || b.is_infinity();

  if(prod_inf && c.is_infinity())
  {
    if(prod_sign != c.get_sign())
      return ieee_float_valuet::NaN(spec);
    return prod_sign ? ieee_float_valuet::minus_infinity(spec)
                     : ieee_float_valuet::plus_infinity(spec);
  }

  if(prod_inf)
  {
    return prod_sign ? ieee_float_valuet::minus_infinity(spec)
                     : ieee_float_valuet::plus_infinity(spec);
  }

  if(c.is_infinity())
  {
    return c.get_sign() ? ieee_float_valuet::minus_infinity(spec)
                        : ieee_float_valuet::plus_infinity(spec);
  }

  const bool prod_zero = a.is_zero() || b.is_zero();
  if(prod_zero && c.is_zero())
  {
    const bool res_sign = (prod_sign == c.get_sign())
                            ? prod_sign
                            : (rm == ieee_floatt::ROUND_TO_MINUS_INF);
    ieee_float_valuet z = ieee_float_valuet::zero(spec);
    z.set_sign(res_sign);
    return z;
  }

  if(prod_zero)
    return c;

  mp_integer prod_m = a.get_fraction() * b.get_fraction();
  if(prod_sign)
    prod_m.negate();
  const mp_integer prod_e =
    (a.get_exponent() - spec.f) + (b.get_exponent() - spec.f);

  if(c.is_zero())
  {
    ieee_floatt res(spec, rm);
    res.build(prod_m, prod_e);
    return res;
  }

  mp_integer c_m = c.get_fraction();
  if(c.get_sign())
    c_m.negate();
  const mp_integer c_e = c.get_exponent() - spec.f;

  // Cap exponent gap when one addend is way below the other's sticky bit,
  // avoiding huge arbitrary-precision shifts while remaining bit-exact.
  const mp_integer max_useful_gap = mp_integer(3 * spec.f + 16);
  mp_integer e_min;
  mp_integer sum_m;

  if(prod_e - c_e > max_useful_gap)
  {
    e_min = prod_e - max_useful_gap;
    sum_m = prod_m * power(2, max_useful_gap) + (c_m < 0 ? -1 : 1);
  }
  else if(c_e - prod_e > max_useful_gap)
  {
    e_min = c_e - max_useful_gap;
    sum_m = c_m * power(2, max_useful_gap) + (prod_m < 0 ? -1 : 1);
  }
  else
  {
    e_min = std::min(prod_e, c_e);
    sum_m = prod_m * power(2, prod_e - e_min) + c_m * power(2, c_e - e_min);
  }

  if(sum_m == 0)
  {
    ieee_float_valuet z = ieee_float_valuet::zero(spec);
    z.set_sign(rm == ieee_floatt::ROUND_TO_MINUS_INF);
    return z;
  }

  ieee_floatt res(spec, rm);
  res.build(sum_m, e_min);
  return res;
}

float_dyadic_cellt make_float_prefix_cell(
  const ieee_float_spect &spec,
  const mp_integer &raw_value,
  unsigned prefix_bits)
{
  PRECONDITION(!spec.x86_extended);
  PRECONDITION(spec.f > 0 && spec.e > 0);
  const std::size_t width = spec.width();
  PRECONDITION(prefix_bits >= 1 && prefix_bits <= width);

  ieee_float_valuet val(spec);
  val.unpack(raw_value);

  float_dyadic_cellt cell;
  cell.spec = spec;

  if(val.is_NaN())
  {
    cell.cell_class = float_cell_classt::NAN_CLASS;
    cell.depth = static_cast<unsigned>(spec.f);
    cell.prefix_bits = static_cast<unsigned>(width);
    cell.lo = ieee_float_valuet::NaN(spec);
    cell.hi = cell.lo;
    return cell;
  }
  if(val.is_infinity())
  {
    cell.cell_class = val.get_sign() ? float_cell_classt::MINUS_INF
                                     : float_cell_classt::PLUS_INF;
    cell.depth = static_cast<unsigned>(spec.f);
    cell.prefix_bits = static_cast<unsigned>(width);
    cell.lo = val;
    cell.hi = val;
    return cell;
  }
  if(val.is_zero())
  {
    cell.cell_class = val.get_sign() ? float_cell_classt::MINUS_ZERO
                                     : float_cell_classt::PLUS_ZERO;
    cell.depth = static_cast<unsigned>(spec.f);
    cell.prefix_bits = static_cast<unsigned>(width);
    cell.lo = val;
    cell.hi = val;
    return cell;
  }

  cell.cell_class = float_cell_classt::FINITE_NONZERO;
  cell.prefix_bits = prefix_bits;
  cell.depth = (prefix_bits > 1 + spec.e)
                 ? static_cast<unsigned>(prefix_bits - 1 - spec.e)
                 : 0u;

  const mp_integer sign_bit_val = power(2, width - 1);
  const bool sign = (raw_value / sign_bit_val) != 0;
  const mp_integer mag = raw_value % sign_bit_val;

  const std::size_t shift = width - prefix_bits;
  const mp_integer step = power(2, shift);
  const mp_integer mag_prefix = mag / step;

  mp_integer raw_lo_mag = mag_prefix * step;
  mp_integer raw_hi_mag = raw_lo_mag + step - 1;

  if(raw_lo_mag == 0)
  {
    raw_lo_mag = 1;
    cell.excludes_zero = true;
  }

  const mp_integer max_finite_mag = spec.max_exponent() * power(2, spec.f) - 1;
  if(raw_hi_mag > max_finite_mag)
  {
    raw_hi_mag = max_finite_mag;
    cell.excludes_inf_nan = true;
  }

  cell.lo = ieee_float_valuet(spec);
  cell.hi = ieee_float_valuet(spec);
  if(!sign)
  {
    cell.lo.unpack(raw_lo_mag);
    cell.hi.unpack(raw_hi_mag);
  }
  else
  {
    cell.lo.unpack(sign_bit_val + raw_hi_mag);
    cell.hi.unpack(sign_bit_val + raw_lo_mag);
  }

  cell.key = raw_value / step;
  return cell;
}

float_dyadic_cellt make_float_dyadic_cell(
  const ieee_float_spect &spec,
  const mp_integer &raw_value,
  unsigned mantissa_depth)
{
  const unsigned clamped =
    std::min(mantissa_depth, static_cast<unsigned>(spec.f));
  const unsigned prefix_bits = static_cast<unsigned>(1 + spec.e) + clamped;
  return make_float_prefix_cell(spec, raw_value, prefix_bits);
}

float_dyadic_cellt make_float_interval_cell(
  const ieee_float_spect &spec,
  const ieee_float_valuet &lo,
  const ieee_float_valuet &hi)
{
  PRECONDITION(!lo.is_NaN() && !lo.is_infinity());
  PRECONDITION(!hi.is_NaN() && !hi.is_infinity());
  PRECONDITION(lo <= hi);

  float_dyadic_cellt cell;
  cell.spec = spec;
  cell.cell_class = float_cell_classt::FINITE_INTERVAL;
  cell.depth = 0;
  cell.prefix_bits = 0;
  cell.lo = lo;
  cell.hi = hi;
  cell.key = lo.pack() * power(2, spec.width()) + hi.pack();
  return cell;
}

bool float_cell_contains(
  const float_dyadic_cellt &cell,
  const ieee_float_valuet &val)
{
  switch(cell.cell_class)
  {
  case float_cell_classt::NAN_CLASS:
    return val.is_NaN();
  case float_cell_classt::PLUS_INF:
    return val.is_infinity() && !val.get_sign();
  case float_cell_classt::MINUS_INF:
    return val.is_infinity() && val.get_sign();
  case float_cell_classt::PLUS_ZERO:
    return val.is_zero() && !val.get_sign();
  case float_cell_classt::MINUS_ZERO:
    return val.is_zero() && val.get_sign();
  case float_cell_classt::FINITE_NONZERO:
    return !val.is_NaN() && !val.is_infinity() && !val.is_zero() &&
           val >= cell.lo && val <= cell.hi;
  case float_cell_classt::FINITE_INTERVAL:
    return !val.is_NaN() && !val.is_infinity() && val >= cell.lo &&
           val <= cell.hi;
  }
  UNREACHABLE;
}

float_dyadic_cellt make_float_ladder_cell(
  const ieee_float_spect &spec,
  const mp_integer &raw_value,
  bool allow_zero,
  unsigned level)
{
  ieee_float_valuet val(spec);
  val.unpack(raw_value);

  const unsigned width = static_cast<unsigned>(spec.width());
  if(
    val.is_NaN() || val.is_infinity() || (val.is_zero() && !allow_zero) ||
    (spec != ieee_float_spect::single_precision() &&
     spec != ieee_float_spect::double_precision()))
  {
    return make_float_prefix_cell(spec, raw_value, width);
  }

  const unsigned exp_end = static_cast<unsigned>(1 + spec.e);
  if(level >= FLOAT_LADDER_INTERVAL_LEVELS)
  {
    const unsigned extra = level - FLOAT_LADDER_INTERVAL_LEVELS;
    const unsigned pbits = std::min(width, exp_end + 17u + extra);
    return make_float_prefix_cell(spec, raw_value, pbits);
  }

  const auto mk_val = [&](double d)
  {
    ieee_float_valuet out(spec);
    if(spec == ieee_float_spect::single_precision())
      out.from_float(static_cast<float>(d));
    else
      out.from_double(d);
    return out;
  };

  const int min_mod_exp =
    (spec == ieee_float_spect::single_precision()) ? -100 : -500;
  const int max_mod_exp =
    (spec == ieee_float_spect::single_precision()) ? 100 : 500;

  if(val.is_zero())
  {
    if(level == 0)
      return make_float_interval_cell(spec, mk_val(-0.25), mk_val(0.25));
    if(level == 1)
    {
      return val.get_sign()
               ? make_float_interval_cell(spec, mk_val(-0.25), mk_val(0.0))
               : make_float_interval_cell(spec, mk_val(0.0), mk_val(0.25));
    }
    const int exp = std::max(min_mod_exp, -4 * static_cast<int>(level - 1));
    const double r = std::ldexp(1.0, exp);
    return make_float_interval_cell(spec, mk_val(-r), mk_val(r));
  }

  const double x = (spec == ieee_float_spect::single_precision())
                     ? static_cast<double>(val.to_float())
                     : val.to_double();
  const double ax = std::fabs(x);
  int m_exp = 0;
  const double frac = std::frexp(ax, &m_exp);
  const int c_exp = (frac == 0.5) ? (m_exp - 1) : m_exp;

  if(c_exp < min_mod_exp || c_exp > max_mod_exp)
  {
    if(allow_zero && c_exp < min_mod_exp && level == 0)
      return make_float_interval_cell(spec, mk_val(-0.25), mk_val(0.25));
    if(allow_zero && c_exp < min_mod_exp && level == 1)
    {
      return x >= 0.0
               ? make_float_interval_cell(spec, mk_val(0.0), mk_val(0.25))
               : make_float_interval_cell(spec, mk_val(-0.25), mk_val(0.0));
    }
    return make_float_prefix_cell(spec, raw_value, std::min(width, 1u + level));
  }

  const ieee_float_valuet zero = ieee_float_valuet::zero(spec);
  const auto try_interval = [&](double lo_d, double hi_d) -> float_dyadic_cellt
  {
    const ieee_float_valuet lo_v = mk_val(lo_d);
    const ieee_float_valuet hi_v = mk_val(hi_d);
    if(
      !lo_v.is_NaN() && !lo_v.is_infinity() && !hi_v.is_NaN() &&
      !hi_v.is_infinity() && lo_v <= val && val <= hi_v &&
      (allow_zero || !(lo_v <= zero && hi_v >= zero)))
    {
      return make_float_interval_cell(spec, lo_v, hi_v);
    }
    return make_float_prefix_cell(
      spec, raw_value, std::min(width, exp_end + level));
  };

  const auto grid_interval = [&](int h_exp) -> float_dyadic_cellt
  {
    const double scaled = std::ldexp(x, -h_exp);
    double q_lo = 0.0;
    double q_hi = 0.0;
    if(x > 0.0)
    {
      q_hi = std::ceil(scaled);
      q_lo = q_hi - 1.0;
    }
    else
    {
      q_lo = std::floor(scaled);
      q_hi = q_lo + 1.0;
    }
    return try_interval(std::ldexp(q_lo, h_exp), std::ldexp(q_hi, h_exp));
  };

  const int r_exp = std::max(c_exp, -2);
  if(level == 0)
  {
    if(allow_zero)
    {
      const double step = std::ldexp(1.0, r_exp - 2);
      const double R_q = std::max(0.25, std::ceil(ax / step) * step);
      return try_interval(-R_q, R_q);
    }
    const double lo = std::ldexp(1.0, c_exp - 1);
    const double hi = std::ldexp(1.0, c_exp);
    return x > 0.0 ? try_interval(lo, hi) : try_interval(-hi, -lo);
  }
  if(level == 1)
  {
    if(allow_zero)
    {
      const double R = std::ldexp(1.0, r_exp);
      return x > 0.0 ? try_interval(0.0, R) : try_interval(-R, 0.0);
    }
    return grid_interval(c_exp - 2);
  }
  if(level == 2)
  {
    if(allow_zero)
    {
      const double step = std::ldexp(1.0, c_exp - 3);
      const double R_8 = std::ceil(ax / step) * step;
      return try_interval(-R_8, R_8);
    }
    return grid_interval(c_exp - 3);
  }
  if(level == 3)
  {
    const double lo = std::ldexp(1.0, c_exp - 1);
    const double hi = std::ldexp(1.0, c_exp);
    return x > 0.0 ? try_interval(lo, hi) : try_interval(-hi, -lo);
  }

  const int k = static_cast<int>(level - 3);
  return grid_interval(c_exp - 1 - k);
}

literalt encode_float_dyadic_cell(
  propt &prop,
  float_utilst &float_utils,
  const bvt &bv,
  const float_dyadic_cellt &cell,
  const mp_integer &raw_value)
{
  const std::size_t width = cell.spec.width();
  PRECONDITION(bv.size() == width);
  float_utils.spec = cell.spec;

  switch(cell.cell_class)
  {
  case float_cell_classt::NAN_CLASS:
    return float_utils.is_NaN(bv);
  case float_cell_classt::PLUS_INF:
    return float_utils.is_plus_inf(bv);
  case float_cell_classt::MINUS_INF:
    return float_utils.is_minus_inf(bv);
  case float_cell_classt::PLUS_ZERO:
    return prop.land(!float_utils.sign_bit(bv), float_utils.is_zero(bv));
  case float_cell_classt::MINUS_ZERO:
    return prop.land(float_utils.sign_bit(bv), float_utils.is_zero(bv));
  case float_cell_classt::FINITE_NONZERO:
  {
    const std::string bits = integer2binary(raw_value, width);
    CHECK_RETURN(bits.size() == width);

    const std::size_t pbits =
      cell.prefix_bits > 0
        ? cell.prefix_bits
        : static_cast<std::size_t>(1 + cell.spec.e + cell.depth);

    bvt lits;
    lits.reserve(
      pbits + (cell.excludes_zero ? 1 : 0) + (cell.excludes_inf_nan ? 1 : 0));

    const std::size_t start_bit = width - pbits;
    for(std::size_t i = start_bit; i < width; ++i)
    {
      const bool bit_is_one = bits[width - 1 - i] == '1';
      lits.push_back(bit_is_one ? bv[i] : !bv[i]);
    }
    if(cell.excludes_zero)
      lits.push_back(!float_utils.is_zero(bv));
    if(cell.excludes_inf_nan)
      lits.push_back(!float_utils.exponent_all_ones(bv));

    return prop.land(lits);
  }
  case float_cell_classt::FINITE_INTERVAL:
    return prop.land(
      float_utils.relation(
        float_utils.build_constant(cell.lo), float_utilst::relt::LE, bv),
      float_utils.relation(
        bv, float_utilst::relt::LE, float_utils.build_constant(cell.hi)));
  }
  UNREACHABLE;
}

float_boundt compute_float_op_bounds(
  const irep_idt &op_id,
  const std::vector<float_dyadic_cellt> &cells,
  ieee_floatt::rounding_modet rm)
{
  PRECONDITION(!cells.empty());
  const ieee_float_spect &spec = cells.front().spec;
  const ieee_float_valuet zero = ieee_float_valuet::zero(spec);

  if(
    op_id == ID_floatbv_div && cells.size() >= 2 &&
    cells[1].cell_class == float_cell_classt::FINITE_INTERVAL)
  {
    PRECONDITION(!(cells[1].lo <= zero && cells[1].hi >= zero));
  }
  if(
    op_id == ID_floatbv_div && cells.size() >= 2 &&
    (cells[1].cell_class == float_cell_classt::PLUS_ZERO ||
     cells[1].cell_class == float_cell_classt::MINUS_ZERO) &&
    cells[0].cell_class == float_cell_classt::FINITE_INTERVAL)
  {
    PRECONDITION(!(cells[0].lo <= zero && cells[0].hi >= zero));
  }

  bool has_inf = false;
  bool has_zero_straddling_interval = false;
  for(const float_dyadic_cellt &cell : cells)
  {
    if(
      cell.cell_class == float_cell_classt::PLUS_INF ||
      cell.cell_class == float_cell_classt::MINUS_INF)
    {
      has_inf = true;
    }
    if(
      cell.cell_class == float_cell_classt::FINITE_INTERVAL &&
      cell.lo <= zero && cell.hi >= zero)
    {
      has_zero_straddling_interval = true;
    }
  }
  PRECONDITION(!(has_inf && has_zero_straddling_interval));

  const auto eval_corner = [&](const std::vector<ieee_float_valuet> &args)
  {
    if(op_id == ID_floatbv_fma)
    {
      PRECONDITION(args.size() == 3);
      return ieee_float_eval_fma(args[0], args[1], args[2], rm);
    }

    PRECONDITION(args.size() == 2);
    ieee_floatt res(args[0], rm);
    const ieee_floatt rhs(args[1], rm);
    if(op_id == ID_floatbv_plus)
      res += rhs;
    else if(op_id == ID_floatbv_minus)
      res -= rhs;
    else if(op_id == ID_floatbv_mult)
      res *= rhs;
    else if(op_id == ID_floatbv_div)
      return ieee_float_eval_div(args[0], args[1], rm);
    else
      UNREACHABLE;
    return static_cast<ieee_float_valuet>(res);
  };

  const std::size_t n = cells.size();
  std::vector<std::vector<ieee_float_valuet>> endpoints(n);
  bool any_non_singleton = false;
  for(std::size_t i = 0; i < n; ++i)
  {
    if(cells[i].cell_class == float_cell_classt::FINITE_INTERVAL)
      any_non_singleton = true;

    if(
      (cells[i].cell_class == float_cell_classt::FINITE_NONZERO ||
       cells[i].cell_class == float_cell_classt::FINITE_INTERVAL) &&
      cells[i].lo.pack() != cells[i].hi.pack())
    {
      any_non_singleton = true;
      endpoints[i] = {cells[i].lo, cells[i].hi};
    }
    else
    {
      endpoints[i] = {cells[i].lo};
    }
  }

  std::vector<ieee_float_valuet> corners;
  std::size_t total = 1;
  for(const auto &ep : endpoints)
    total *= ep.size();
  corners.reserve(total);

  std::vector<ieee_float_valuet> args(n);
  for(std::size_t mask = 0; mask < total; ++mask)
  {
    std::size_t tmp = mask;
    for(std::size_t i = 0; i < n; ++i)
    {
      args[i] = endpoints[i][tmp % endpoints[i].size()];
      tmp /= endpoints[i].size();
    }
    corners.push_back(eval_corner(args));
  }

  for(const ieee_float_valuet &c : corners)
  {
    if(c.is_NaN())
    {
      float_boundt b;
      b.kind = float_boundt::kindt::EXACT_NAN;
      b.lo = ieee_float_valuet::NaN(spec);
      b.hi = b.lo;
      return b;
    }
  }

  bool all_same_bits = true;
  const mp_integer first_pack = corners.front().pack();
  for(const ieee_float_valuet &c : corners)
  {
    if(c.pack() != first_pack)
    {
      all_same_bits = false;
      break;
    }
  }

  if(all_same_bits)
  {
    if(corners.front().is_zero() && any_non_singleton)
    {
      return float_boundt{
        float_boundt::kindt::INTERVAL, corners.front(), corners.front()};
    }
    float_boundt b;
    b.kind = float_boundt::kindt::EXACT_BITS;
    b.lo = corners.front();
    b.hi = corners.front();
    return b;
  }

  ieee_float_valuet min_val = corners.front();
  ieee_float_valuet max_val = corners.front();
  for(std::size_t i = 1; i < corners.size(); ++i)
  {
    if(corners[i] < min_val)
      min_val = corners[i];
    if(corners[i] > max_val)
      max_val = corners[i];
  }

  return float_boundt{float_boundt::kindt::INTERVAL, min_val, max_val};
}

namespace
{
long double cell_value_to_ld(const ieee_float_valuet &v)
{
  if(v.spec == ieee_float_spect::single_precision())
    return static_cast<long double>(v.to_float());
  PRECONDITION(v.spec == ieee_float_spect::double_precision());
  return static_cast<long double>(v.to_double());
}

ieee_float_valuet
make_spec_val(const ieee_float_spect &spec, double v_double, float v_float)
{
  ieee_float_valuet res(spec);
  if(spec == ieee_float_spect::single_precision())
    res.from_float(v_float);
  else
  {
    PRECONDITION(spec == ieee_float_spect::double_precision());
    res.from_double(v_double);
  }
  return res;
}

long double pad_ld_outward(long double y, bool up, const ieee_float_spect &spec)
{
  if(!std::isfinite(y))
    return y;
  // More ULPs if platform long double has only 53 mantissa bits.
  const int steps = (std::numeric_limits<long double>::digits <= 53)
                      ? (spec == ieee_float_spect::double_precision() ? 32 : 16)
                      : (spec == ieee_float_spect::double_precision() ? 16 : 8);
  const long double target = up ? std::numeric_limits<long double>::infinity()
                                : -std::numeric_limits<long double>::infinity();
  for(int i = 0; i < steps; ++i)
    y = std::nextafter(y, target);
  return y;
}

/// Largest value of \p spec that is not above \p y. A finite \p y beyond the
/// largest finite value rounds down to that value, never to infinity: a libm
/// with an error of a few ULPs may return it.
ieee_float_valuet floor_to_spec(const ieee_float_spect &spec, long double y)
{
  if(std::isnan(y))
    return ieee_float_valuet::NaN(spec);
  if(std::isinf(y))
  {
    return y > 0 ? ieee_float_valuet::plus_infinity(spec)
                 : ieee_float_valuet::minus_infinity(spec);
  }

  if(spec == ieee_float_spect::single_precision())
  {
    if(y > static_cast<long double>(std::numeric_limits<float>::max()))
      return ieee_float_valuet::fltmax(spec);
    if(y < -static_cast<long double>(std::numeric_limits<float>::max()))
      return ieee_float_valuet::minus_infinity(spec);
    float f = static_cast<float>(y);
    if(static_cast<long double>(f) > y)
      f = std::nextafter(f, -std::numeric_limits<float>::infinity());
    ieee_float_valuet out(spec);
    out.from_float(f);
    return out;
  }

  PRECONDITION(spec == ieee_float_spect::double_precision());
  if(y > static_cast<long double>(std::numeric_limits<double>::max()))
    return ieee_float_valuet::fltmax(spec);
  if(y < -static_cast<long double>(std::numeric_limits<double>::max()))
    return ieee_float_valuet::minus_infinity(spec);
  double d = static_cast<double>(y);
  if(static_cast<long double>(d) > y)
    d = std::nextafter(d, -std::numeric_limits<double>::infinity());
  ieee_float_valuet out(spec);
  out.from_double(d);
  return out;
}

/// Smallest value of \p spec that is not below \p y (see floor_to_spec).
ieee_float_valuet ceil_to_spec(const ieee_float_spect &spec, long double y)
{
  if(std::isnan(y))
    return ieee_float_valuet::NaN(spec);
  if(std::isinf(y))
  {
    return y > 0 ? ieee_float_valuet::plus_infinity(spec)
                 : ieee_float_valuet::minus_infinity(spec);
  }

  if(spec == ieee_float_spect::single_precision())
  {
    if(y < -static_cast<long double>(std::numeric_limits<float>::max()))
    {
      ieee_float_valuet nmax = ieee_float_valuet::fltmax(spec);
      nmax.set_sign(true);
      return nmax;
    }
    if(y > static_cast<long double>(std::numeric_limits<float>::max()))
      return ieee_float_valuet::plus_infinity(spec);
    float f = static_cast<float>(y);
    if(static_cast<long double>(f) < y)
      f = std::nextafter(f, std::numeric_limits<float>::infinity());
    ieee_float_valuet out(spec);
    out.from_float(f);
    return out;
  }

  PRECONDITION(spec == ieee_float_spect::double_precision());
  if(y < -static_cast<long double>(std::numeric_limits<double>::max()))
  {
    ieee_float_valuet nmax = ieee_float_valuet::fltmax(spec);
    nmax.set_sign(true);
    return nmax;
  }
  if(y > static_cast<long double>(std::numeric_limits<double>::max()))
    return ieee_float_valuet::plus_infinity(spec);
  double d = static_cast<double>(y);
  if(static_cast<long double>(d) < y)
    d = std::nextafter(d, std::numeric_limits<double>::infinity());
  ieee_float_valuet out(spec);
  out.from_double(d);
  return out;
}

ieee_float_valuet
round_nearest_spec(const ieee_float_spect &spec, long double y)
{
  if(spec == ieee_float_spect::single_precision())
  {
    ieee_float_valuet out(spec);
    out.from_float(static_cast<float>(y));
    return out;
  }
  PRECONDITION(spec == ieee_float_spect::double_precision());
  ieee_float_valuet out(spec);
  out.from_double(static_cast<double>(y));
  return out;
}

ieee_float_valuet
step_float_ulps(const ieee_float_valuet &v, unsigned ulps, bool up)
{
  if(ulps == 0 || v.is_NaN() || v.is_infinity())
    return v;
  const ieee_float_spect &spec = v.spec;
  // For IEEE-754 float/double, no non-zero <math.h> transcendental output lies
  // within a few ULPs of 0.0 except in the subnormal neighborhood of x = 0,
  // where C99 Annex F / libm preserve sign.
  const bool neg = v.get_sign();
  if(spec == ieee_float_spect::single_precision())
  {
    float x = v.to_float();
    const float target = up ? std::numeric_limits<float>::infinity()
                            : -std::numeric_limits<float>::infinity();
    for(unsigned i = 0; i < ulps; ++i)
    {
      if(!up && !neg && x <= 0.0f)
        return make_spec_val(spec, 0.0, 0.0f);
      if(up && neg && x >= 0.0f)
        return make_spec_val(spec, -0.0, -0.0f);
      x = std::nextafter(x, target);
    }
    if(!up && !neg && x <= 0.0f)
      return make_spec_val(spec, 0.0, 0.0f);
    if(up && neg && x >= 0.0f)
      return make_spec_val(spec, -0.0, -0.0f);
    return make_spec_val(spec, 0.0, x);
  }
  PRECONDITION(spec == ieee_float_spect::double_precision());
  double x = v.to_double();
  const double target = up ? std::numeric_limits<double>::infinity()
                           : -std::numeric_limits<double>::infinity();
  for(unsigned i = 0; i < ulps; ++i)
  {
    if(!up && !neg && x <= 0.0)
      return make_spec_val(spec, 0.0, 0.0f);
    if(up && neg && x >= 0.0)
      return make_spec_val(spec, -0.0, -0.0f);
    x = std::nextafter(x, target);
  }
  if(!up && !neg && x <= 0.0)
    return make_spec_val(spec, 0.0, 0.0f);
  if(up && neg && x >= 0.0)
    return make_spec_val(spec, -0.0, -0.0f);
  return make_spec_val(spec, x, 0.0f);
}

float_boundt finalize_math_interval(
  const ieee_float_valuet &lo,
  const ieee_float_valuet &hi,
  bool is_point)
{
  if(is_point && lo.pack() == hi.pack())
    return float_boundt{float_boundt::kindt::EXACT_BITS, lo, hi};
  return float_boundt{float_boundt::kindt::INTERVAL, lo, hi};
}

bool interval_hits_multiple(
  long double a,
  long double b,
  long double offset,
  long double period)
{
  const long double k_lo = std::ceil((a - offset) / period);
  const long double k_hi = std::floor((b - offset) / period);
  return k_lo <= k_hi;
}

void try_attach_linear_mantissa_bound(
  dyadic_math_opt op,
  const float_dyadic_cellt &cell,
  long double trig_ld_limit,
  unsigned libm_ulp,
  float_boundt &haar_bound)
{
  const ieee_float_spect &spec = cell.spec;
  if(
    cell.cell_class != float_cell_classt::FINITE_NONZERO ||
    cell.prefix_bits < static_cast<unsigned>(1 + spec.e) ||
    cell.excludes_zero || cell.excludes_inf_nan)
  {
    return;
  }

  if(spec.f <= cell.depth)
    return;
  const unsigned s = static_cast<unsigned>(spec.f - cell.depth);
  if(s < 4)
    return;

  if(
    haar_bound.kind != float_boundt::kindt::INTERVAL || haar_bound.may_be_nan ||
    haar_bound.lo.is_zero() || haar_bound.hi.is_zero() ||
    haar_bound.lo.is_NaN() || haar_bound.hi.is_NaN() ||
    haar_bound.lo.is_infinity() || haar_bound.hi.is_infinity() ||
    !haar_bound.lo.is_normal() || !haar_bound.hi.is_normal())
  {
    return;
  }

  if(!cell.lo.is_normal() || !cell.hi.is_normal())
    return;

  const mp_integer frac_mod = power(2, spec.f);
  const mp_integer exp_mod = power(2, spec.e);

  const bool s_x = cell.lo.get_sign();
  if(cell.hi.get_sign() != s_x)
    return;
  const mp_integer ex_lo = (cell.lo.pack() / frac_mod) % exp_mod;
  const mp_integer ex_hi = (cell.hi.pack() / frac_mod) % exp_mod;
  if(ex_lo != ex_hi || ex_lo < 1 || ex_lo > exp_mod - 2)
    return;

  const bool s_y = haar_bound.lo.get_sign();
  if(haar_bound.hi.get_sign() != s_y)
    return;
  const mp_integer ey_lo = (haar_bound.lo.pack() / frac_mod) % exp_mod;
  const mp_integer ey_hi = (haar_bound.hi.pack() / frac_mod) % exp_mod;
  if(ey_lo != ey_hi || ey_lo < 1 || ey_lo > exp_mod - 2)
    return;

  const mp_integer step = power(2, s);
  const mp_integer raw_base = cell.key * step;
  const std::uint64_t u_max = (std::uint64_t(1) << s) - 1;
  const long double u_max_ld = static_cast<long double>(u_max);

  ieee_float_valuet x_u0_v(spec), x_uU_v(spec);
  x_u0_v.unpack(raw_base);
  x_uU_v.unpack(raw_base + mp_integer(u_max));
  const long double x0_ld = cell_value_to_ld(x_u0_v);
  const long double xU_ld = cell_value_to_ld(x_uU_v);

  if(
    (op == dyadic_math_opt::SIN || op == dyadic_math_opt::COS ||
     op == dyadic_math_opt::TAN) &&
    std::max(std::fabs(x0_ld), std::fabs(xU_ld)) > trig_ld_limit)
  {
    return;
  }
  if(
    (op == dyadic_math_opt::ASIN || op == dyadic_math_opt::ACOS) &&
    std::max(std::fabs(x0_ld), std::fabs(xU_ld)) > 0.9999L)
  {
    return;
  }

  const int bias = (1 << (static_cast<int>(spec.e) - 1)) - 1;
  const int e_x = static_cast<int>(numeric_cast_v<std::int64_t>(ex_lo));
  const int e_y = static_cast<int>(numeric_cast_v<std::int64_t>(ey_lo));
  const long double dx_du =
    std::ldexp(s_x ? -1.0L : 1.0L, e_x - bias - static_cast<int>(spec.f));
  const long double y_sign = s_y ? -1.0L : 1.0L;
  const long double base_y = std::ldexp(1.0L, e_y - bias);
  const long double gp_scale =
    std::ldexp(y_sign * (s_x ? -1.0L : 1.0L), e_x - e_y);

  const auto eval_f_fp = [&](long double x, long double &fx, long double &fpx)
  {
    switch(op)
    {
    case dyadic_math_opt::SIN:
      fx = std::sin(x);
      fpx = std::cos(x);
      return;
    case dyadic_math_opt::COS:
      fx = std::cos(x);
      fpx = -std::sin(x);
      return;
    case dyadic_math_opt::TAN:
      fx = std::tan(x);
      fpx = 1.0L + fx * fx;
      return;
    case dyadic_math_opt::EXP:
      fx = std::exp(x);
      fpx = fx;
      return;
    case dyadic_math_opt::LOG:
      fx = std::log(x);
      fpx = 1.0L / x;
      return;
    case dyadic_math_opt::SQRT:
      fx = std::sqrt(x);
      fpx = 0.5L / fx;
      return;
    case dyadic_math_opt::ATAN:
      fx = std::atan(x);
      fpx = 1.0L / (1.0L + x * x);
      return;
    case dyadic_math_opt::ASIN:
      fx = std::asin(x);
      fpx = 1.0L / std::sqrt(1.0L - x * x);
      return;
    case dyadic_math_opt::ACOS:
      fx = std::acos(x);
      fpx = -1.0L / std::sqrt(1.0L - x * x);
      return;
    }
    UNREACHABLE;
  };

  const auto eval_g_gp = [&](long double u_ld, long double &g, long double &gp)
  {
    const long double x = x0_ld + dx_du * u_ld;
    long double fx = 0.0L;
    long double fpx = 0.0L;
    eval_f_fp(x, fx, fpx);
    g =
      std::ldexp(y_sign * fx - base_y, static_cast<int>(spec.f) - (e_y - bias));
    gp = gp_scale * fpx;
  };

  long double g0 = 0.0L, gp0 = 0.0L;
  long double gU = 0.0L, gpU = 0.0L;
  long double g_mid = 0.0L, gp_mid = 0.0L;
  eval_g_gp(0.0L, g0, gp0);
  eval_g_gp(u_max_ld, gU, gpU);
  eval_g_gp(0.5L * u_max_ld, g_mid, gp_mid);

  if(
    !std::isfinite(g0) || !std::isfinite(gp0) || !std::isfinite(gU) ||
    !std::isfinite(gpU) || !std::isfinite(g_mid))
  {
    return;
  }

  const long double alpha = (gU - g0) / u_max_ld;
  if(!std::isfinite(alpha) || alpha == 0.0L)
    return;

  unsigned shift_r = 4u;
  const unsigned max_shift_r = std::min(s, 20u);
  while(shift_r < max_shift_r &&
        std::fabs(alpha) * std::ldexp(1.0L, static_cast<int>(shift_r)) < 8.0L)
  {
    ++shift_r;
  }
  const long double scaled_alpha =
    alpha * std::ldexp(1.0L, static_cast<int>(shift_r));
  if(!std::isfinite(scaled_alpha) || std::fabs(scaled_alpha) < 0.5L)
    return;

  static constexpr int ALLOWED_Q[] = {-64, -48, -32, -24, -16, -12, -8, -6,
                                      -4,  -3,  -2,  -1,  1,   2,   3,  4,
                                      6,   8,   12,  16,  24,  32,  48, 64};

  int best_q = ALLOWED_Q[0];
  long double best_err =
    std::fabs(scaled_alpha - static_cast<long double>(best_q));
  for(const int cand_q : ALLOWED_Q)
  {
    const long double err =
      std::fabs(scaled_alpha - static_cast<long double>(cand_q));
    if(err < best_err)
    {
      best_err = err;
      best_q = cand_q;
    }
  }

  int sgn_fpp = 0;
  switch(op)
  {
  case dyadic_math_opt::EXP:
    sgn_fpp = 1;
    break;
  case dyadic_math_opt::LOG:
  case dyadic_math_opt::SQRT:
    sgn_fpp = -1;
    break;
  case dyadic_math_opt::ATAN:
    sgn_fpp = s_x ? 1 : -1;
    break;
  case dyadic_math_opt::SIN:
  case dyadic_math_opt::COS:
    sgn_fpp = s_y ? 1 : -1;
    break;
  case dyadic_math_opt::TAN:
    sgn_fpp = s_y ? -1 : 1;
    break;
  case dyadic_math_opt::ASIN:
    sgn_fpp = s_x ? -1 : 1;
    break;
  case dyadic_math_opt::ACOS:
    sgn_fpp = s_x ? 1 : -1;
    break;
  }
  const int concavity_sign = sgn_fpp * (s_y ? -1 : 1);

  const long double slope_q =
    std::ldexp(static_cast<long double>(best_q), -static_cast<int>(shift_r));
  const long double R_0 = g0;
  const long double R_U = gU - slope_q * u_max_ld;
  const long double R_mid = g_mid - slope_q * (0.5L * u_max_ld);
  const long double dR_0 = gp0 - slope_q;
  const long double dR_U = gpU - slope_q;
  const long double eps_d =
    1e-13L * (1.0L + std::fabs(gp0) + std::fabs(gpU)) * u_max_ld;

  long double R_min = 0.0L;
  long double R_max = 0.0L;
  if(concavity_sign > 0)
  {
    if(dR_0 > dR_U + 1e-11L)
      return;
    R_max = std::max(R_0, R_U);
    const long double d0 = dR_0 - 1e-13L * (1.0L + std::fabs(gp0));
    const long double dU = dR_U + 1e-13L * (1.0L + std::fabs(gpU));
    if(d0 >= 0.0L)
      R_min = R_0;
    else if(dU <= 0.0L)
      R_min = R_U;
    else
    {
      const long double denom = d0 - dU;
      if(std::fabs(denom) < 1e-18L)
        R_min = std::min(R_0, R_U);
      else
      {
        const long double u_star =
          std::clamp((R_U - R_0 - u_max_ld * dU) / denom, 0.0L, u_max_ld);
        R_min = std::min(R_0 + d0 * u_star, R_U + dU * (u_star - u_max_ld));
      }
    }
  }
  else
  {
    if(dR_0 < dR_U - 1e-11L)
      return;
    R_min = std::min(R_0, R_U);
    const long double d0 = dR_0 + 1e-13L * (1.0L + std::fabs(gp0));
    const long double dU = dR_U - 1e-13L * (1.0L + std::fabs(gpU));
    if(d0 <= 0.0L)
      R_max = R_0;
    else if(dU >= 0.0L)
      R_max = R_U;
    else
    {
      const long double denom = d0 - dU;
      if(std::fabs(denom) < 1e-18L)
        R_max = std::max(R_0, R_U);
      else
      {
        const long double u_star =
          std::clamp((R_U - R_0 - u_max_ld * dU) / denom, 0.0L, u_max_ld);
        R_max = std::max(R_0 + d0 * u_star, R_U + dU * (u_star - u_max_ld));
      }
    }
  }

  R_min = std::min(R_min, R_mid) - eps_d;
  R_max = std::max(R_max, R_mid) + eps_d;

  if(
    !std::isfinite(R_min) || !std::isfinite(R_max) ||
    std::fabs(R_min) > 1e17L || std::fabs(R_max) > 1e17L)
  {
    return;
  }

  const long double ulp_margin =
    static_cast<long double>(std::max(4u, libm_ulp + 2u));
  long double c_lo_ld = 0.0L;
  long double c_hi_ld = 0.0L;
  if(best_q > 0)
  {
    c_lo_ld = std::floor(R_min) - ulp_margin;
    c_hi_ld = std::ceil(R_max + 1.0L) + ulp_margin;
  }
  else
  {
    c_lo_ld = std::floor(R_min - 1.0L) - ulp_margin;
    c_hi_ld = std::ceil(R_max) + ulp_margin;
  }

  if(
    !std::isfinite(c_lo_ld) || !std::isfinite(c_hi_ld) ||
    std::fabs(c_lo_ld) > 1e17L || std::fabs(c_hi_ld) > 1e17L)
  {
    return;
  }

  const mp_integer c_lo(static_cast<long long>(c_lo_ld));
  const mp_integer c_hi(static_cast<long long>(c_hi_ld));
  if(c_lo > c_hi)
    return;

  const mp_integer haar_span = abs_mp(
    (haar_bound.hi.pack() % frac_mod) - (haar_bound.lo.pack() % frac_mod));
  if((c_hi - c_lo) * 2 > haar_span)
    return;

  haar_bound.linear.active = true;
  haar_bound.linear.u_bits = s;
  haar_bound.linear.raw_base = raw_base;
  haar_bound.linear.res_sign = s_y;
  haar_bound.linear.res_exp = ey_lo;
  haar_bound.linear.q = best_q;
  haar_bound.linear.shift_r = shift_r;
  haar_bound.linear.c_lo = c_lo;
  haar_bound.linear.c_hi = c_hi;
}
} // namespace

std::optional<dyadic_math_opt> parse_dyadic_math_op(const irep_idt &symbol_id)
{
  static const std::unordered_map<std::string, dyadic_math_opt> table = {
    {"__CPROVER_dyadic_math_sin", dyadic_math_opt::SIN},
    {"__CPROVER_dyadic_math_sinf", dyadic_math_opt::SIN},
    {"__CPROVER_dyadic_math_cos", dyadic_math_opt::COS},
    {"__CPROVER_dyadic_math_cosf", dyadic_math_opt::COS},
    {"__CPROVER_dyadic_math_tan", dyadic_math_opt::TAN},
    {"__CPROVER_dyadic_math_tanf", dyadic_math_opt::TAN},
    {"__CPROVER_dyadic_math_exp", dyadic_math_opt::EXP},
    {"__CPROVER_dyadic_math_expf", dyadic_math_opt::EXP},
    {"__CPROVER_dyadic_math_log", dyadic_math_opt::LOG},
    {"__CPROVER_dyadic_math_logf", dyadic_math_opt::LOG},
    {"__CPROVER_dyadic_math_sqrt", dyadic_math_opt::SQRT},
    {"__CPROVER_dyadic_math_sqrtf", dyadic_math_opt::SQRT},
    {"__CPROVER_dyadic_math_atan", dyadic_math_opt::ATAN},
    {"__CPROVER_dyadic_math_atanf", dyadic_math_opt::ATAN},
    {"__CPROVER_dyadic_math_asin", dyadic_math_opt::ASIN},
    {"__CPROVER_dyadic_math_asinf", dyadic_math_opt::ASIN},
    {"__CPROVER_dyadic_math_acos", dyadic_math_opt::ACOS},
    {"__CPROVER_dyadic_math_acosf", dyadic_math_opt::ACOS},
  };

  const auto it = table.find(id2string(symbol_id));
  if(it == table.end())
    return std::nullopt;
  return it->second;
}

std::optional<dyadic_binary_math_opt>
parse_dyadic_binary_math_op(const irep_idt &symbol_id)
{
  static const std::unordered_map<std::string, dyadic_binary_math_opt> table = {
    {"__CPROVER_dyadic_math_atan2", dyadic_binary_math_opt::ATAN2},
    {"__CPROVER_dyadic_math_atan2f", dyadic_binary_math_opt::ATAN2},
    {"__CPROVER_dyadic_math_hypot", dyadic_binary_math_opt::HYPOT},
    {"__CPROVER_dyadic_math_hypotf", dyadic_binary_math_opt::HYPOT},
  };

  const auto it = table.find(id2string(symbol_id));
  if(it == table.end())
    return std::nullopt;
  return it->second;
}

float_boundt compute_unary_math_bounds(
  dyadic_math_opt op,
  const float_dyadic_cellt &cell,
  unsigned libm_ulp,
  bool enable_linear)
{
  const ieee_float_spect &spec = cell.spec;
  PRECONDITION(
    spec == ieee_float_spect::single_precision() ||
    spec == ieee_float_spect::double_precision());

  const unsigned eff_ulp = (op == dyadic_math_opt::SQRT) ? 0u : libm_ulp;

  const auto exact_nan = [&]()
  {
    const ieee_float_valuet n = ieee_float_valuet::NaN(spec);
    return float_boundt{float_boundt::kindt::EXACT_NAN, n, n};
  };
  const auto exact_val = [&](const ieee_float_valuet &v)
  { return float_boundt{float_boundt::kindt::EXACT_BITS, v, v}; };
  const auto irrational_const = [&](long double val)
  {
    const ieee_float_valuet rn = round_nearest_spec(spec, val);
    if(eff_ulp == 0)
      return exact_val(rn);
    return float_boundt{
      float_boundt::kindt::INTERVAL,
      step_float_ulps(rn, eff_ulp, false),
      step_float_ulps(rn, eff_ulp, true)};
  };
  const ieee_float_valuet pzero = make_spec_val(spec, 0.0, 0.0f);
  const ieee_float_valuet nzero = make_spec_val(spec, -0.0, -0.0f);
  const ieee_float_valuet one = ieee_float_valuet::one(spec);
  const ieee_float_valuet mone = make_spec_val(spec, -1.0, -1.0f);

  const long double pi = 3.141592653589793238462643383279502884L;
  const long double two_pi = 2.0L * pi;
  const long double half_pi = 0.5L * pi;

  // Special-class exact boundary handling.
  switch(cell.cell_class)
  {
  case float_cell_classt::NAN_CLASS:
    return exact_nan();
  case float_cell_classt::PLUS_INF:
    switch(op)
    {
    case dyadic_math_opt::SIN:
    case dyadic_math_opt::COS:
    case dyadic_math_opt::TAN:
    case dyadic_math_opt::ASIN:
    case dyadic_math_opt::ACOS:
      return exact_nan();
    case dyadic_math_opt::EXP:
    case dyadic_math_opt::LOG:
    case dyadic_math_opt::SQRT:
      return exact_val(ieee_float_valuet::plus_infinity(spec));
    case dyadic_math_opt::ATAN:
      return irrational_const(half_pi);
    }
    UNREACHABLE;
  case float_cell_classt::MINUS_INF:
    switch(op)
    {
    case dyadic_math_opt::SIN:
    case dyadic_math_opt::COS:
    case dyadic_math_opt::TAN:
    case dyadic_math_opt::LOG:
    case dyadic_math_opt::SQRT:
    case dyadic_math_opt::ASIN:
    case dyadic_math_opt::ACOS:
      return exact_nan();
    case dyadic_math_opt::EXP:
      return exact_val(pzero);
    case dyadic_math_opt::ATAN:
      return irrational_const(-half_pi);
    }
    UNREACHABLE;
  case float_cell_classt::PLUS_ZERO:
    switch(op)
    {
    case dyadic_math_opt::SIN:
    case dyadic_math_opt::TAN:
    case dyadic_math_opt::SQRT:
    case dyadic_math_opt::ATAN:
    case dyadic_math_opt::ASIN:
      return exact_val(pzero);
    case dyadic_math_opt::COS:
    case dyadic_math_opt::EXP:
      return exact_val(one);
    case dyadic_math_opt::ACOS:
      return irrational_const(half_pi);
    case dyadic_math_opt::LOG:
      return exact_val(ieee_float_valuet::minus_infinity(spec));
    }
    UNREACHABLE;
  case float_cell_classt::MINUS_ZERO:
    switch(op)
    {
    case dyadic_math_opt::SIN:
    case dyadic_math_opt::TAN:
    case dyadic_math_opt::SQRT:
    case dyadic_math_opt::ATAN:
    case dyadic_math_opt::ASIN:
      return exact_val(nzero);
    case dyadic_math_opt::COS:
    case dyadic_math_opt::EXP:
      return exact_val(one);
    case dyadic_math_opt::ACOS:
      return irrational_const(half_pi);
    case dyadic_math_opt::LOG:
      return exact_val(ieee_float_valuet::minus_infinity(spec));
    }
    UNREACHABLE;
  case float_cell_classt::FINITE_NONZERO:
    break;
  case float_cell_classt::FINITE_INTERVAL:
    UNREACHABLE;
  }

  const bool is_point = (cell.lo.pack() == cell.hi.pack());
  const long double x_lo = cell_value_to_ld(cell.lo);
  const long double x_hi = cell_value_to_ld(cell.hi);

  if((op == dyadic_math_opt::SQRT || op == dyadic_math_opt::LOG) && x_hi < 0.0L)
    return exact_nan();

  if(
    (op == dyadic_math_opt::ASIN || op == dyadic_math_opt::ACOS) &&
    (x_lo > 1.0L || x_hi < -1.0L))
  {
    return exact_nan();
  }

  // Exact IEEE-754 sqrt at a single point.
  if(op == dyadic_math_opt::SQRT && is_point)
  {
    if(spec == ieee_float_spect::single_precision())
      return exact_val(make_spec_val(spec, 0.0, std::sqrt(cell.lo.to_float())));
    return exact_val(make_spec_val(spec, std::sqrt(cell.lo.to_double()), 0.0f));
  }

  // Exact libm range reduction for sin/cos/tan on huge magnitudes at a point.
  const long double trig_ld_limit =
    (spec == ieee_float_spect::single_precision())
      ? 1e8L
      : ((std::numeric_limits<long double>::digits >= 64) ? 1e6L : 256.0L);

  if(
    (op == dyadic_math_opt::SIN || op == dyadic_math_opt::COS ||
     op == dyadic_math_opt::TAN) &&
    std::max(std::fabs(x_lo), std::fabs(x_hi)) > trig_ld_limit)
  {
    if(!is_point)
    {
      if(op == dyadic_math_opt::TAN)
      {
        return float_boundt{
          float_boundt::kindt::INTERVAL,
          ieee_float_valuet::minus_infinity(spec),
          ieee_float_valuet::plus_infinity(spec)};
      }
      return float_boundt{float_boundt::kindt::INTERVAL, mone, one};
    }

    if(spec == ieee_float_spect::single_precision())
    {
      const float x = cell.lo.to_float();
      const float y =
        (op == dyadic_math_opt::SIN)
          ? std::sin(x)
          : ((op == dyadic_math_opt::COS) ? std::cos(x) : std::tan(x));
      if(!std::isfinite(y))
      {
        return float_boundt{
          float_boundt::kindt::INTERVAL,
          ieee_float_valuet::minus_infinity(spec),
          ieee_float_valuet::plus_infinity(spec)};
      }
      const unsigned trig_ulps = std::max(2u, eff_ulp);
      const ieee_float_valuet y_v = make_spec_val(spec, 0.0, y);
      ieee_float_valuet lo_v = step_float_ulps(y_v, trig_ulps, false);
      ieee_float_valuet hi_v = step_float_ulps(y_v, trig_ulps, true);
      if(op != dyadic_math_opt::TAN)
      {
        if(lo_v < mone)
          lo_v = mone;
        if(hi_v > one)
          hi_v = one;
      }
      return float_boundt{float_boundt::kindt::INTERVAL, lo_v, hi_v};
    }
    else
    {
      const double x = cell.lo.to_double();
      const double y =
        (op == dyadic_math_opt::SIN)
          ? std::sin(x)
          : ((op == dyadic_math_opt::COS) ? std::cos(x) : std::tan(x));
      if(!std::isfinite(y))
      {
        return float_boundt{
          float_boundt::kindt::INTERVAL,
          ieee_float_valuet::minus_infinity(spec),
          ieee_float_valuet::plus_infinity(spec)};
      }
      const unsigned trig_ulps = std::max(2u, eff_ulp);
      const ieee_float_valuet y_v = make_spec_val(spec, y, 0.0f);
      ieee_float_valuet lo_v = step_float_ulps(y_v, trig_ulps, false);
      ieee_float_valuet hi_v = step_float_ulps(y_v, trig_ulps, true);
      if(op != dyadic_math_opt::TAN)
      {
        if(lo_v < mone)
          lo_v = mone;
        if(hi_v > one)
          hi_v = one;
      }
      return float_boundt{float_boundt::kindt::INTERVAL, lo_v, hi_v};
    }
  }

  const auto eval_ld = [&](long double x) -> long double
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

  if(is_point)
  {
    if(
      (op == dyadic_math_opt::LOG || op == dyadic_math_opt::ACOS) &&
      cell.lo == one)
    {
      return exact_val(pzero);
    }

    const long double y = eval_ld(x_lo);
    const long double y_lo = pad_ld_outward(y, false, spec);
    const long double y_hi = pad_ld_outward(y, true, spec);

    ieee_float_valuet lo_v = floor_to_spec(spec, y_lo);
    ieee_float_valuet hi_v = ceil_to_spec(spec, y_hi);
    const ieee_float_valuet rn_lo = round_nearest_spec(spec, y_lo);
    const ieee_float_valuet rn_hi = round_nearest_spec(spec, y_hi);

    if(eff_ulp == 0 && rn_lo.pack() == rn_hi.pack())
      return exact_val(rn_lo);

    if(eff_ulp > 0)
    {
      lo_v = step_float_ulps(lo_v, eff_ulp, false);
      hi_v = step_float_ulps(hi_v, eff_ulp, true);
    }

    if(op == dyadic_math_opt::EXP && lo_v < pzero)
      lo_v = pzero;
    if(op == dyadic_math_opt::SIN || op == dyadic_math_opt::COS)
    {
      if(lo_v < mone)
        lo_v = mone;
      if(hi_v > one)
        hi_v = one;
    }
    if(op == dyadic_math_opt::ASIN)
    {
      const ieee_float_valuet mhp = floor_to_spec(spec, -half_pi);
      const ieee_float_valuet php = ceil_to_spec(spec, half_pi);
      if(lo_v < mhp)
        lo_v = mhp;
      if(hi_v > php)
        hi_v = php;
    }
    if(op == dyadic_math_opt::ACOS)
    {
      const ieee_float_valuet ppi = ceil_to_spec(spec, pi);
      if(lo_v < pzero)
        lo_v = pzero;
      if(hi_v > ppi)
        hi_v = ppi;
    }

    return finalize_math_interval(lo_v, hi_v, true);
  }

  // Non-point interval [x_lo, x_hi].
  if(
    (op == dyadic_math_opt::SIN || op == dyadic_math_opt::COS) &&
    (x_hi - x_lo >= two_pi))
  {
    return float_boundt{float_boundt::kindt::INTERVAL, mone, one};
  }

  if(op == dyadic_math_opt::TAN)
  {
    const long double eps =
      std::max(1e-13L, 1e-13L * std::max(std::fabs(x_lo), std::fabs(x_hi)));
    if(
      (x_hi - x_lo >= pi) ||
      interval_hits_multiple(x_lo - eps, x_hi + eps, half_pi, pi))
    {
      return float_boundt{
        float_boundt::kindt::INTERVAL,
        ieee_float_valuet::minus_infinity(spec),
        ieee_float_valuet::plus_infinity(spec)};
    }
  }

  const bool domain_straddles_asin_acos =
    (op == dyadic_math_opt::ASIN || op == dyadic_math_opt::ACOS) &&
    (x_lo < -1.0L || x_hi > 1.0L);

  const long double eval_x_lo =
    (op == dyadic_math_opt::ASIN || op == dyadic_math_opt::ACOS)
      ? std::max(x_lo, -1.0L)
      : x_lo;
  const long double eval_x_hi =
    (op == dyadic_math_opt::ASIN || op == dyadic_math_opt::ACOS)
      ? std::min(x_hi, 1.0L)
      : x_hi;

  const long double y0 = eval_ld(eval_x_lo);
  const long double y1 = eval_ld(eval_x_hi);
  long double min_y = std::min(y0, y1);
  long double max_y = std::max(y0, y1);

  const bool wide_double_trig =
    (spec == ieee_float_spect::double_precision()) &&
    (op == dyadic_math_opt::SIN || op == dyadic_math_opt::COS) &&
    (std::max(std::fabs(x_lo), std::fabs(x_hi)) > 256.0L);

  if(wide_double_trig)
  {
    const double d0 = (op == dyadic_math_opt::SIN)
                        ? std::sin(cell.lo.to_double())
                        : std::cos(cell.lo.to_double());
    const double d1 = (op == dyadic_math_opt::SIN)
                        ? std::sin(cell.hi.to_double())
                        : std::cos(cell.hi.to_double());
    min_y = std::min(
      {min_y, static_cast<long double>(d0), static_cast<long double>(d1)});
    max_y = std::max(
      {max_y, static_cast<long double>(d0), static_cast<long double>(d1)});
  }

  min_y = pad_ld_outward(min_y, false, spec);
  max_y = pad_ld_outward(max_y, true, spec);

  ieee_float_valuet lo_v = floor_to_spec(spec, min_y);
  ieee_float_valuet hi_v = ceil_to_spec(spec, max_y);

  if(wide_double_trig)
  {
    double lo_d = lo_v.to_double();
    double hi_d = hi_v.to_double();
    lo_d = std::nextafter(
      std::nextafter(lo_d, -std::numeric_limits<double>::infinity()),
      -std::numeric_limits<double>::infinity());
    hi_d = std::nextafter(
      std::nextafter(hi_d, std::numeric_limits<double>::infinity()),
      std::numeric_limits<double>::infinity());
    lo_d = std::max(-1.0, lo_d);
    hi_d = std::min(1.0, hi_d);
    lo_v = make_spec_val(spec, lo_d, 0.0f);
    hi_v = make_spec_val(spec, hi_d, 0.0f);
  }

  if(eff_ulp > 0)
  {
    lo_v = step_float_ulps(lo_v, eff_ulp, false);
    hi_v = step_float_ulps(hi_v, eff_ulp, true);
  }

  switch(op)
  {
  case dyadic_math_opt::SIN:
  {
    const long double eps =
      std::max(1e-13L, 1e-13L * std::max(std::fabs(x_lo), std::fabs(x_hi)));
    const long double a = x_lo - eps;
    const long double b = x_hi + eps;
    if(interval_hits_multiple(a, b, half_pi, two_pi))
      hi_v = one;
    if(interval_hits_multiple(a, b, 1.5L * pi, two_pi))
      lo_v = mone;
    if(lo_v < mone)
      lo_v = mone;
    if(hi_v > one)
      hi_v = one;
    break;
  }
  case dyadic_math_opt::COS:
  {
    const long double eps =
      std::max(1e-13L, 1e-13L * std::max(std::fabs(x_lo), std::fabs(x_hi)));
    const long double a = x_lo - eps;
    const long double b = x_hi + eps;
    if(interval_hits_multiple(a, b, 0.0L, two_pi))
      hi_v = one;
    if(interval_hits_multiple(a, b, pi, two_pi))
      lo_v = mone;
    if(lo_v < mone)
      lo_v = mone;
    if(hi_v > one)
      hi_v = one;
    break;
  }
  case dyadic_math_opt::TAN:
    break;
  case dyadic_math_opt::EXP:
    if(lo_v < pzero)
      lo_v = pzero;
    if(cell.lo > pzero && lo_v < one)
      lo_v = one;
    if(cell.hi < pzero && hi_v > one)
      hi_v = one;
    break;
  case dyadic_math_opt::LOG:
    if(cell.lo >= one && lo_v < pzero)
      lo_v = pzero;
    if(cell.hi <= one && hi_v > pzero)
      hi_v = pzero;
    break;
  case dyadic_math_opt::SQRT:
    if(lo_v < pzero)
      lo_v = pzero;
    break;
  case dyadic_math_opt::ATAN:
    if(cell.lo > pzero && lo_v < pzero)
      lo_v = pzero;
    if(cell.hi < pzero && hi_v > nzero)
      hi_v = nzero;
    break;
  case dyadic_math_opt::ASIN:
  {
    const ieee_float_valuet mhp = floor_to_spec(spec, -half_pi);
    const ieee_float_valuet php = ceil_to_spec(spec, half_pi);
    if(lo_v < mhp)
      lo_v = mhp;
    if(hi_v > php)
      hi_v = php;
    break;
  }
  case dyadic_math_opt::ACOS:
  {
    const ieee_float_valuet ppi = ceil_to_spec(spec, pi);
    if(lo_v < pzero)
      lo_v = pzero;
    if(hi_v > ppi)
      hi_v = ppi;
    break;
  }
  }

  float_boundt haar_bound{float_boundt::kindt::INTERVAL, lo_v, hi_v};
  haar_bound.may_be_nan = domain_straddles_asin_acos;
  if(enable_linear && !haar_bound.may_be_nan)
    try_attach_linear_mantissa_bound(
      op, cell, trig_ld_limit, eff_ulp, haar_bound);
  return haar_bound;
}

float_boundt compute_binary_math_bounds(
  dyadic_binary_math_opt op,
  const float_dyadic_cellt &c0,
  const float_dyadic_cellt &c1,
  unsigned libm_ulp)
{
  const ieee_float_spect &spec = c0.spec;
  PRECONDITION(c1.spec == spec);
  PRECONDITION(
    spec == ieee_float_spect::single_precision() ||
    spec == ieee_float_spect::double_precision());

  const auto exact_nan = [&]()
  {
    const ieee_float_valuet n = ieee_float_valuet::NaN(spec);
    return float_boundt{float_boundt::kindt::EXACT_NAN, n, n};
  };
  const auto exact_val = [&](const ieee_float_valuet &v)
  { return float_boundt{float_boundt::kindt::EXACT_BITS, v, v}; };
  const ieee_float_valuet pzero = make_spec_val(spec, 0.0, 0.0f);
  const ieee_float_valuet nzero = make_spec_val(spec, -0.0, -0.0f);

  const bool c0_inf = c0.cell_class == float_cell_classt::PLUS_INF ||
                      c0.cell_class == float_cell_classt::MINUS_INF;
  const bool c1_inf = c1.cell_class == float_cell_classt::PLUS_INF ||
                      c1.cell_class == float_cell_classt::MINUS_INF;
  const bool c0_nan = c0.cell_class == float_cell_classt::NAN_CLASS;
  const bool c1_nan = c1.cell_class == float_cell_classt::NAN_CLASS;

  if(op == dyadic_binary_math_opt::HYPOT)
  {
    // C99 F.9.4.3: hypot(+-Inf, y) == +Inf even if y is NaN.
    if(c0_inf || c1_inf)
      return exact_val(ieee_float_valuet::plus_infinity(spec));
    if(c0_nan || c1_nan)
      return exact_nan();

    const auto min_abs_ld = [&](const float_dyadic_cellt &c) -> long double
    {
      if(c.lo <= pzero && c.hi >= pzero)
        return 0.0L;
      return std::min(
        std::fabs(cell_value_to_ld(c.lo)), std::fabs(cell_value_to_ld(c.hi)));
    };
    const auto max_abs_ld = [&](const float_dyadic_cellt &c) -> long double
    {
      return std::max(
        std::fabs(cell_value_to_ld(c.lo)), std::fabs(cell_value_to_ld(c.hi)));
    };

    const long double min_ax = min_abs_ld(c0);
    const long double min_ay = min_abs_ld(c1);
    const long double max_ax = max_abs_ld(c0);
    const long double max_ay = max_abs_ld(c1);

    const bool is_2d_point =
      (c0.lo.pack() == c0.hi.pack()) && (c1.lo.pack() == c1.hi.pack());

    if(is_2d_point)
    {
      if(min_ax == 0.0L && min_ay == 0.0L)
        return exact_val(pzero);
      const long double y = std::hypot(min_ax, min_ay);
      const long double y_lo = pad_ld_outward(y, false, spec);
      const long double y_hi = pad_ld_outward(y, true, spec);
      const ieee_float_valuet rn_lo = round_nearest_spec(spec, y_lo);
      const ieee_float_valuet rn_hi = round_nearest_spec(spec, y_hi);
      if(libm_ulp == 0 && rn_lo.pack() == rn_hi.pack())
        return exact_val(rn_lo);
      ieee_float_valuet lo_v = floor_to_spec(spec, y_lo);
      ieee_float_valuet hi_v = ceil_to_spec(spec, y_hi);
      if(libm_ulp > 0)
      {
        lo_v = step_float_ulps(lo_v, libm_ulp, false);
        hi_v = step_float_ulps(hi_v, libm_ulp, true);
      }
      if(lo_v < pzero)
        lo_v = pzero;
      return finalize_math_interval(lo_v, hi_v, true);
    }

    const long double min_y =
      pad_ld_outward(std::hypot(min_ax, min_ay), false, spec);
    const long double max_y =
      pad_ld_outward(std::hypot(max_ax, max_ay), true, spec);
    ieee_float_valuet lo_v = floor_to_spec(spec, min_y);
    ieee_float_valuet hi_v = ceil_to_spec(spec, max_y);
    if(libm_ulp > 0)
    {
      lo_v = step_float_ulps(lo_v, libm_ulp, false);
      hi_v = step_float_ulps(hi_v, libm_ulp, true);
    }
    if(lo_v < pzero)
      lo_v = pzero;
    return float_boundt{float_boundt::kindt::INTERVAL, lo_v, hi_v};
  }

  // ATAN2(y = c0, x = c1) per C99 Annex F.9.1.4.
  if(c0_nan || c1_nan)
    return exact_nan();

  const long double pi = 3.141592653589793238462643383279502884L;
  const long double half_pi = 0.5L * pi;
  const ieee_float_valuet pi_lo = floor_to_spec(spec, -pi);
  const ieee_float_valuet pi_hi = ceil_to_spec(spec, pi);

  const auto clamp_pi_interval =
    [&](ieee_float_valuet lo_v, ieee_float_valuet hi_v, bool is_point)
  {
    if(lo_v < pi_lo)
      lo_v = pi_lo;
    if(hi_v > pi_hi)
      hi_v = pi_hi;
    return finalize_math_interval(lo_v, hi_v, is_point);
  };

  const auto from_ld_outward = [&](long double val, bool is_point)
  {
    const long double y_lo = pad_ld_outward(val, false, spec);
    const long double y_hi = pad_ld_outward(val, true, spec);
    const ieee_float_valuet rn_lo = round_nearest_spec(spec, y_lo);
    const ieee_float_valuet rn_hi = round_nearest_spec(spec, y_hi);
    if(is_point && libm_ulp == 0 && rn_lo.pack() == rn_hi.pack())
      return exact_val(rn_lo);
    ieee_float_valuet lo_v = floor_to_spec(spec, y_lo);
    ieee_float_valuet hi_v = ceil_to_spec(spec, y_hi);
    if(libm_ulp > 0)
    {
      lo_v = step_float_ulps(lo_v, libm_ulp, false);
      hi_v = step_float_ulps(hi_v, libm_ulp, true);
    }
    return clamp_pi_interval(lo_v, hi_v, is_point);
  };

  const auto contains_zero_non_singleton = [&](const float_dyadic_cellt &c)
  {
    return (c.cell_class == float_cell_classt::FINITE_INTERVAL ||
            c.cell_class == float_cell_classt::FINITE_NONZERO) &&
           c.lo.pack() != c.hi.pack() && c.lo <= pzero && c.hi >= pzero;
  };

  if(contains_zero_non_singleton(c0) || contains_zero_non_singleton(c1))
    return float_boundt{float_boundt::kindt::INTERVAL, pi_lo, pi_hi};

  const bool y_zero = c0.cell_class == float_cell_classt::PLUS_ZERO ||
                      c0.cell_class == float_cell_classt::MINUS_ZERO;
  const bool x_zero = c1.cell_class == float_cell_classt::PLUS_ZERO ||
                      c1.cell_class == float_cell_classt::MINUS_ZERO;

  if(y_zero)
  {
    const bool y_neg = (c0.cell_class == float_cell_classt::MINUS_ZERO);
    if(
      c1.cell_class == float_cell_classt::PLUS_ZERO ||
      c1.cell_class == float_cell_classt::PLUS_INF ||
      (!c1_inf && !x_zero && !c1.lo.get_sign()))
    {
      return exact_val(y_neg ? nzero : pzero);
    }
    return from_ld_outward(y_neg ? -pi : pi, true);
  }

  if(x_zero)
  {
    const bool y_neg = c0_inf ? (c0.cell_class == float_cell_classt::MINUS_INF)
                              : c0.lo.get_sign();
    return from_ld_outward(y_neg ? -half_pi : half_pi, true);
  }

  if(c0_inf)
  {
    const bool y_neg = (c0.cell_class == float_cell_classt::MINUS_INF);
    if(c1.cell_class == float_cell_classt::PLUS_INF)
      return from_ld_outward(y_neg ? -0.25L * pi : 0.25L * pi, true);
    if(c1.cell_class == float_cell_classt::MINUS_INF)
      return from_ld_outward(y_neg ? -0.75L * pi : 0.75L * pi, true);
    return from_ld_outward(y_neg ? -half_pi : half_pi, true);
  }

  if(c1_inf)
  {
    const bool y_neg = c0.lo.get_sign();
    if(c1.cell_class == float_cell_classt::PLUS_INF)
      return exact_val(y_neg ? nzero : pzero);
    return from_ld_outward(y_neg ? -pi : pi, true);
  }

  // Both c0 and c1 are finite non-zero cells strictly inside one open quadrant.
  const bool is_2d_point =
    (c0.lo.pack() == c0.hi.pack()) && (c1.lo.pack() == c1.hi.pack());

  const long double ys[2] = {cell_value_to_ld(c0.lo), cell_value_to_ld(c0.hi)};
  const long double xs[2] = {cell_value_to_ld(c1.lo), cell_value_to_ld(c1.hi)};

  if(is_2d_point)
  {
    const long double val = std::atan2(ys[0], xs[0]);
    if(val == 0.0L)
      return exact_val(std::signbit(val) ? nzero : pzero);
    return from_ld_outward(val, true);
  }

  const long double a00 = std::atan2(ys[0], xs[0]);
  const long double a01 = std::atan2(ys[0], xs[1]);
  const long double a10 = std::atan2(ys[1], xs[0]);
  const long double a11 = std::atan2(ys[1], xs[1]);
  const long double min_y =
    pad_ld_outward(std::min({a00, a01, a10, a11}), false, spec);
  const long double max_y =
    pad_ld_outward(std::max({a00, a01, a10, a11}), true, spec);

  ieee_float_valuet lo_v = floor_to_spec(spec, min_y);
  ieee_float_valuet hi_v = ceil_to_spec(spec, max_y);
  if(libm_ulp > 0)
  {
    lo_v = step_float_ulps(lo_v, libm_ulp, false);
    hi_v = step_float_ulps(hi_v, libm_ulp, true);
  }
  return clamp_pi_interval(lo_v, hi_v, false);
}
