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
    return witness.is_NaN() || witness < lo || witness > hi;
  }
  UNREACHABLE;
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
      res /= rhs;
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
    y = std::nextafterl(y, target);
  return y;
}

ieee_float_valuet floor_to_spec(const ieee_float_spect &spec, long double y)
{
  if(std::isnan(y))
    return ieee_float_valuet::NaN(spec);

  if(spec == ieee_float_spect::single_precision())
  {
    if(y > 3.4028236e38L)
      return ieee_float_valuet::plus_infinity(spec);
    if(y > static_cast<long double>(std::numeric_limits<float>::max()))
      return ieee_float_valuet::fltmax(spec);
    if(y < -static_cast<long double>(std::numeric_limits<float>::max()))
      return ieee_float_valuet::minus_infinity(spec);
    float f = static_cast<float>(y);
    if(static_cast<long double>(f) > y)
      f = std::nextafterf(f, -std::numeric_limits<float>::infinity());
    ieee_float_valuet out(spec);
    out.from_float(f);
    return out;
  }

  PRECONDITION(spec == ieee_float_spect::double_precision());
  if(y > 1.7976931348623160e+308L)
    return ieee_float_valuet::plus_infinity(spec);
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

ieee_float_valuet ceil_to_spec(const ieee_float_spect &spec, long double y)
{
  if(std::isnan(y))
    return ieee_float_valuet::NaN(spec);

  if(spec == ieee_float_spect::single_precision())
  {
    if(y < -3.4028236e38L)
      return ieee_float_valuet::minus_infinity(spec);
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
      f = std::nextafterf(f, std::numeric_limits<float>::infinity());
    ieee_float_valuet out(spec);
    out.from_float(f);
    return out;
  }

  PRECONDITION(spec == ieee_float_spect::double_precision());
  if(y < -1.7976931348623160e+308L)
    return ieee_float_valuet::minus_infinity(spec);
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
  const long double k_lo = std::ceill((a - offset) / period);
  const long double k_hi = std::floorl((b - offset) / period);
  return k_lo <= k_hi;
}
} // namespace

std::optional<dyadic_math_opt> parse_dyadic_math_op(const irep_idt &symbol_id)
{
  static const std::unordered_map<std::string, dyadic_math_opt> table = {
    {"__CPROVER_dyadic_math_sin", dyadic_math_opt::SIN},
    {"__CPROVER_dyadic_math_sinf", dyadic_math_opt::SIN},
    {"__CPROVER_dyadic_math_cos", dyadic_math_opt::COS},
    {"__CPROVER_dyadic_math_cosf", dyadic_math_opt::COS},
    {"__CPROVER_dyadic_math_exp", dyadic_math_opt::EXP},
    {"__CPROVER_dyadic_math_expf", dyadic_math_opt::EXP},
    {"__CPROVER_dyadic_math_log", dyadic_math_opt::LOG},
    {"__CPROVER_dyadic_math_logf", dyadic_math_opt::LOG},
    {"__CPROVER_dyadic_math_sqrt", dyadic_math_opt::SQRT},
    {"__CPROVER_dyadic_math_sqrtf", dyadic_math_opt::SQRT},
    {"__CPROVER_dyadic_math_atan", dyadic_math_opt::ATAN},
    {"__CPROVER_dyadic_math_atanf", dyadic_math_opt::ATAN},
  };

  const auto it = table.find(id2string(symbol_id));
  if(it == table.end())
    return std::nullopt;
  return it->second;
}

float_boundt
compute_unary_math_bounds(dyadic_math_opt op, const float_dyadic_cellt &cell)
{
  const ieee_float_spect &spec = cell.spec;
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
  const ieee_float_valuet one = ieee_float_valuet::one(spec);
  const ieee_float_valuet mone = make_spec_val(spec, -1.0, -1.0f);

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
      return exact_nan();
    case dyadic_math_opt::EXP:
    case dyadic_math_opt::LOG:
    case dyadic_math_opt::SQRT:
      return exact_val(ieee_float_valuet::plus_infinity(spec));
    case dyadic_math_opt::ATAN:
    {
      const long double half_pi = 1.570796326794896619231321691639751442L;
      const ieee_float_valuet v = round_nearest_spec(spec, half_pi);
      return exact_val(v);
    }
    }
    UNREACHABLE;
  case float_cell_classt::MINUS_INF:
    switch(op)
    {
    case dyadic_math_opt::SIN:
    case dyadic_math_opt::COS:
    case dyadic_math_opt::LOG:
    case dyadic_math_opt::SQRT:
      return exact_nan();
    case dyadic_math_opt::EXP:
      return exact_val(pzero);
    case dyadic_math_opt::ATAN:
    {
      const long double nhalf_pi = -1.570796326794896619231321691639751442L;
      const ieee_float_valuet v = round_nearest_spec(spec, nhalf_pi);
      return exact_val(v);
    }
    }
    UNREACHABLE;
  case float_cell_classt::PLUS_ZERO:
    switch(op)
    {
    case dyadic_math_opt::SIN:
    case dyadic_math_opt::SQRT:
    case dyadic_math_opt::ATAN:
      return exact_val(pzero);
    case dyadic_math_opt::COS:
    case dyadic_math_opt::EXP:
      return exact_val(one);
    case dyadic_math_opt::LOG:
      return exact_val(ieee_float_valuet::minus_infinity(spec));
    }
    UNREACHABLE;
  case float_cell_classt::MINUS_ZERO:
    switch(op)
    {
    case dyadic_math_opt::SIN:
    case dyadic_math_opt::SQRT:
    case dyadic_math_opt::ATAN:
      return exact_val(nzero);
    case dyadic_math_opt::COS:
    case dyadic_math_opt::EXP:
      return exact_val(one);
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

  // Exact IEEE-754 sqrt at a single point.
  if(op == dyadic_math_opt::SQRT && is_point)
  {
    if(spec == ieee_float_spect::single_precision())
      return exact_val(make_spec_val(spec, 0.0, std::sqrt(cell.lo.to_float())));
    return exact_val(make_spec_val(spec, std::sqrt(cell.lo.to_double()), 0.0f));
  }

  // Exact libm range reduction for sin/cos on huge magnitudes at a point.
  const long double trig_ld_limit =
    (spec == ieee_float_spect::single_precision())
      ? 1e8L
      : ((std::numeric_limits<long double>::digits >= 64) ? 1e6L : 256.0L);

  if(
    (op == dyadic_math_opt::SIN || op == dyadic_math_opt::COS) &&
    std::max(std::fabsl(x_lo), std::fabsl(x_hi)) > trig_ld_limit)
  {
    if(!is_point)
      return float_boundt{float_boundt::kindt::INTERVAL, mone, one};

    if(spec == ieee_float_spect::single_precision())
    {
      const float x = cell.lo.to_float();
      const float y = (op == dyadic_math_opt::SIN) ? std::sin(x) : std::cos(x);
      const float lo_f = std::max(
        -1.0f,
        std::nextafterf(
          std::nextafterf(y, -std::numeric_limits<float>::infinity()),
          -std::numeric_limits<float>::infinity()));
      const float hi_f = std::min(
        1.0f,
        std::nextafterf(
          std::nextafterf(y, std::numeric_limits<float>::infinity()),
          std::numeric_limits<float>::infinity()));
      return float_boundt{
        float_boundt::kindt::INTERVAL,
        make_spec_val(spec, 0.0, lo_f),
        make_spec_val(spec, 0.0, hi_f)};
    }
    else
    {
      const double x = cell.lo.to_double();
      const double y = (op == dyadic_math_opt::SIN) ? std::sin(x) : std::cos(x);
      const double lo_d = std::max(
        -1.0,
        std::nextafter(
          std::nextafter(y, -std::numeric_limits<double>::infinity()),
          -std::numeric_limits<double>::infinity()));
      const double hi_d = std::min(
        1.0,
        std::nextafter(
          std::nextafter(y, std::numeric_limits<double>::infinity()),
          std::numeric_limits<double>::infinity()));
      return float_boundt{
        float_boundt::kindt::INTERVAL,
        make_spec_val(spec, lo_d, 0.0f),
        make_spec_val(spec, hi_d, 0.0f)};
    }
  }

  const auto eval_ld = [&](long double x) -> long double
  {
    switch(op)
    {
    case dyadic_math_opt::SIN:
      return std::sinl(x);
    case dyadic_math_opt::COS:
      return std::cosl(x);
    case dyadic_math_opt::EXP:
      return std::expl(x);
    case dyadic_math_opt::LOG:
      return std::logl(x);
    case dyadic_math_opt::SQRT:
      return std::sqrtl(x);
    case dyadic_math_opt::ATAN:
      return std::atanl(x);
    }
    UNREACHABLE;
  };

  if(is_point)
  {
    const long double y = eval_ld(x_lo);
    const long double y_lo = pad_ld_outward(y, false, spec);
    const long double y_hi = pad_ld_outward(y, true, spec);

    ieee_float_valuet lo_v = floor_to_spec(spec, y_lo);
    ieee_float_valuet hi_v = ceil_to_spec(spec, y_hi);
    const ieee_float_valuet rn_lo = round_nearest_spec(spec, y_lo);
    const ieee_float_valuet rn_hi = round_nearest_spec(spec, y_hi);

    if(op == dyadic_math_opt::EXP && lo_v < pzero)
      lo_v = pzero;
    if(op == dyadic_math_opt::SIN || op == dyadic_math_opt::COS)
    {
      if(lo_v < mone)
        lo_v = mone;
      if(hi_v > one)
        hi_v = one;
    }

    if(rn_lo.pack() == rn_hi.pack())
      return exact_val(rn_lo);
    return finalize_math_interval(lo_v, hi_v, true);
  }

  // Non-point interval [x_lo, x_hi].
  const long double pi = 3.141592653589793238462643383279502884L;
  const long double two_pi = 2.0L * pi;
  const long double half_pi = 0.5L * pi;

  if(
    (op == dyadic_math_opt::SIN || op == dyadic_math_opt::COS) &&
    (x_hi - x_lo >= two_pi))
  {
    return float_boundt{float_boundt::kindt::INTERVAL, mone, one};
  }

  const long double y0 = eval_ld(x_lo);
  const long double y1 = eval_ld(x_hi);
  long double min_y = std::min(y0, y1);
  long double max_y = std::max(y0, y1);

  const bool wide_double_trig =
    (spec == ieee_float_spect::double_precision()) &&
    (op == dyadic_math_opt::SIN || op == dyadic_math_opt::COS) &&
    (std::max(std::fabsl(x_lo), std::fabsl(x_hi)) > 256.0L);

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

  switch(op)
  {
  case dyadic_math_opt::SIN:
  {
    const long double eps =
      std::max(1e-13L, 1e-13L * std::max(std::fabsl(x_lo), std::fabsl(x_hi)));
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
      std::max(1e-13L, 1e-13L * std::max(std::fabsl(x_lo), std::fabsl(x_hi)));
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
  }

  return float_boundt{float_boundt::kindt::INTERVAL, lo_v, hi_v};
}
