/*******************************************************************\

Module: Dyadic Multi-Resolution Interval Arithmetic

Author: CBMC Contributors

\*******************************************************************/

/// \file
/// Dyadic multi-resolution prefix cells and sound interval bounds for
/// integer/fixed-point and IEEE-754 floating-point refinement.

#ifndef CPROVER_SOLVERS_REFINEMENT_DYADIC_INTERVAL_H
#define CPROVER_SOLVERS_REFINEMENT_DYADIC_INTERVAL_H

#include <util/ieee_float.h>
#include <util/mp_arith.h>

#include <solvers/flattening/bv_utils.h>
#include <solvers/floatbv/float_utils.h>
#include <solvers/prop/prop.h>

#include <array>
#include <cstddef>
#include <optional>
#include <vector>

/// Key uniquely identifying a dyadic cell in an operator's cell trie/map.
struct dyadic_cell_keyt
{
  std::array<unsigned, 3> depths = {0, 0, 0};
  mp_integer rm = 0;
  std::array<unsigned, 3> classes = {0, 0, 0};
  std::array<mp_integer, 3> keys = {0, 0, 0};

  bool operator<(const dyadic_cell_keyt &other) const
  {
    if(depths != other.depths)
      return depths < other.depths;
    if(rm != other.rm)
      return rm < other.rm;
    if(classes != other.classes)
      return classes < other.classes;
    return keys < other.keys;
  }
};

/// Closed integer dyadic cell obtained by fixing the top \p depth MSBs
/// of a \p width-bit signed or unsigned bit-vector.
struct int_dyadic_cellt
{
  std::size_t width = 0;
  bool is_signed = false;
  unsigned depth = 0;
  mp_integer prefix;
  mp_integer lo;
  mp_integer hi;
};

/// Sound integer output constraint over a binary dyadic cell.
struct int_boundt
{
  enum class kindt
  {
    EMPTY_OR_FULL,
    SINGLE_INTERVAL,
    WRAP_DISJUNCTION
  };

  kindt kind = kindt::EMPTY_OR_FULL;
  mp_integer lo;
  mp_integer hi;

  bool contains(const mp_integer &value) const;
};

/// Unpack a raw bit-vector integer in [0, 2^width - 1] to its signed or
/// unsigned mathematical value.
mp_integer
unpack_int_value(const mp_integer &raw, std::size_t width, bool is_signed);

/// Pack a mathematical integer modulo 2^width into [0, 2^width - 1].
mp_integer pack_int_value(const mp_integer &val, std::size_t width);

/// Compute the exact bit-vector result (packed in [0, 2^width - 1]) for
/// `ID_mult`, `ID_div`, or `ID_mod`. Requires \p op1_raw != 0 for div/mod.
mp_integer eval_int_exact_raw(
  const irep_idt &op_id,
  const mp_integer &op0_raw,
  const mp_integer &op1_raw,
  std::size_t width,
  bool is_signed);

/// Classification of an IEEE-754 floating-point operand into exact special
/// boundary classes vs. finite non-zero dyadic cells.
enum class float_cell_classt : unsigned
{
  NAN_CLASS = 0,
  PLUS_INF = 1,
  MINUS_INF = 2,
  PLUS_ZERO = 3,
  MINUS_ZERO = 4,
  FINITE_NONZERO = 5,
  FINITE_INTERVAL = 6
};

/// Number of closed-interval tiers before falling into BIT_PREFIX cells.
constexpr unsigned FLOAT_LADDER_INTERVAL_LEVELS = 20;

/// Exact closed IEEE-754 dyadic cell formed by fixing (sign, exponent, top
/// \p depth mantissa bits) for finite non-zero values, or a singleton special
/// value class.
struct float_dyadic_cellt
{
  ieee_float_spect spec;
  float_cell_classt cell_class = float_cell_classt::FINITE_NONZERO;
  unsigned depth = 0;
  unsigned prefix_bits = 0;
  mp_integer key = 0;
  bool excludes_zero = false;
  bool excludes_inf_nan = false;
  ieee_float_valuet lo;
  ieee_float_valuet hi;
};

/// Sound IEEE-754 output constraint over a dyadic cell.
struct float_boundt
{
  enum class kindt
  {
    EXACT_NAN,
    EXACT_BITS,
    INTERVAL
  };

  struct linear_mantissa_boundt
  {
    bool active = false;
    unsigned u_bits = 0;     // s = f - cell.depth
    mp_integer raw_base = 0; // cell.key * 2^s
    bool res_sign = false;   // s_y
    mp_integer res_exp = 0;  // E_y in [1, 2^e - 2]
    int q = 0;               // nonzero in ALLOWED_Q, denominator 2^shift_r
    unsigned shift_r = 4; // right-shift exponent for dyadic slope q / 2^shift_r
    mp_integer c_lo = 0;
    mp_integer c_hi = 0;
  };

  kindt kind = kindt::EXACT_NAN;
  ieee_float_valuet lo;
  ieee_float_valuet hi;
  bool may_be_nan = false;
  linear_mantissa_boundt linear;

  /// Returns true iff \p witness violates this sound bound.
  bool excludes_witness(const ieee_float_valuet &witness) const;

  /// Returns true iff (\p op0_raw, \p witness) violates either this sound
  /// Haar bound or its attached linear mantissa envelope.
  bool excludes_unary_witness(
    const mp_integer &op0_raw,
    const ieee_float_valuet &witness) const;
};

/// Exact host IEEE-754 fused multiply-add: round_rm(a * b + c).
ieee_float_valuet ieee_float_eval_fma(
  const ieee_float_valuet &a,
  const ieee_float_valuet &b,
  const ieee_float_valuet &c,
  ieee_floatt::rounding_modet rm);

/// Exact host IEEE-754 division: round_rm(lhs / rhs). Unlike
/// ieee_floatt::operator/=, this normalizes a subnormal dividend and keeps
/// the remainder as a sticky bit, so subnormal quotients round correctly.
ieee_float_valuet ieee_float_eval_div(
  const ieee_float_valuet &lhs,
  const ieee_float_valuet &rhs,
  ieee_floatt::rounding_modet rm);

/// Construct the IEEE-754 dyadic cell containing \p raw_value by fixing the
/// top \p prefix_bits of its bit representation in [1, spec.width()].
float_dyadic_cellt make_float_prefix_cell(
  const ieee_float_spect &spec,
  const mp_integer &raw_value,
  unsigned prefix_bits);

/// Construct the IEEE-754 dyadic cell containing \p raw_value at mantissa
/// prefix depth \p mantissa_depth in [0, spec.f].
float_dyadic_cellt make_float_dyadic_cell(
  const ieee_float_spect &spec,
  const mp_integer &raw_value,
  unsigned mantissa_depth);

/// Construct a closed finite IEEE-754 interval cell [lo, hi].
float_dyadic_cellt make_float_interval_cell(
  const ieee_float_spect &spec,
  const ieee_float_valuet &lo,
  const ieee_float_valuet &hi);

/// Construct a canonical multi-resolution float cell at tier \p level
/// (0..19 closed dyadic intervals, >=20 fine BIT_PREFIX up to spec.width()).
float_dyadic_cellt make_float_ladder_cell(
  const ieee_float_spect &spec,
  const mp_integer &raw_value,
  bool allow_zero,
  unsigned level);

/// Return true iff concrete \p val belongs to \p cell.
bool float_cell_contains(
  const float_dyadic_cellt &cell,
  const ieee_float_valuet &val);

/// Build the literal testing whether \p bv lies inside \p cell (0 shifters).
literalt encode_float_dyadic_cell(
  propt &prop,
  float_utilst &float_utils,
  const bvt &bv,
  const float_dyadic_cellt &cell,
  const mp_integer &raw_value);

/// Compute sound output bounds for `ID_floatbv_plus`, `ID_floatbv_minus`,
/// `ID_floatbv_mult`, `ID_floatbv_div`, or `ID_floatbv_fma` over \p cells
/// under rounding mode \p rm.
float_boundt compute_float_op_bounds(
  const irep_idt &op_id,
  const std::vector<float_dyadic_cellt> &cells,
  ieee_floatt::rounding_modet rm);

/// Construct the integer dyadic cell containing \p raw_value (unsigned
/// bit-pattern in [0, 2^width - 1]) at prefix depth \p depth in [1, width].
int_dyadic_cellt make_int_dyadic_cell(
  const mp_integer &raw_value,
  std::size_t width,
  bool is_signed,
  unsigned depth);

/// Build the conjunction literal testing whether \p bv lies in the dyadic
/// prefix cell of \p raw_value at depth \p depth (0 fresh arithmetic gates).
literalt encode_int_dyadic_cell(
  propt &prop,
  const bvt &bv,
  const mp_integer &raw_value,
  unsigned depth);

/// Compute sound mathematical bounds for `ID_mult`, `ID_div`, or `ID_mod`
/// over the product of two integer dyadic cells \p c0 and \p c1.
int_boundt compute_int_op_bounds(
  const irep_idt &op_id,
  const int_dyadic_cellt &c0,
  const int_dyadic_cellt &c1);

/// Supported unary `<math.h>` transcendental/algebraic operations for 1D
/// dyadic MRA refinement.
enum class dyadic_math_opt
{
  SIN,
  COS,
  TAN,
  EXP,
  LOG,
  SQRT,
  ATAN,
  ASIN,
  ACOS
};

/// Supported binary `<math.h>` operations for 2D dyadic MRA refinement.
enum class dyadic_binary_math_opt
{
  ATAN2,
  HYPOT
};

/// Parse a `__CPROVER_dyadic_math_*` symbol identifier into \ref dyadic_math_opt.
std::optional<dyadic_math_opt> parse_dyadic_math_op(const irep_idt &symbol_id);

/// Parse a `__CPROVER_dyadic_math_*` symbol identifier into
/// \ref dyadic_binary_math_opt.
std::optional<dyadic_binary_math_opt>
parse_dyadic_binary_math_op(const irep_idt &symbol_id);

/// Compute rigorous sound output bounds for a unary `<math.h>` operation over
/// the 1D IEEE-754 dyadic cell \p cell.
/// \param libm_ulp: Target `libm` ULP tolerance for non-`sqrt` transcendentals
///   (`0` assumes a 0.5-ULP correctly rounded `CR-libm`; `sqrt` is always
///   IEEE-754 0.5-ULP exact).
/// \param enable_linear: Attach 1st-order shift-and-add linear ($M=2$) wavelet
///   bounds on eligible sub-octave cells when true.
float_boundt compute_unary_math_bounds(
  dyadic_math_opt op,
  const float_dyadic_cellt &cell,
  unsigned libm_ulp = 2,
  bool enable_linear = true);

/// Compute rigorous sound output bounds for a binary `<math.h>` operation over
/// the 2D IEEE-754 dyadic box (\p c0, \p c1).
float_boundt compute_binary_math_bounds(
  dyadic_binary_math_opt op,
  const float_dyadic_cellt &c0,
  const float_dyadic_cellt &c1,
  unsigned libm_ulp = 2);

#endif // CPROVER_SOLVERS_REFINEMENT_DYADIC_INTERVAL_H
