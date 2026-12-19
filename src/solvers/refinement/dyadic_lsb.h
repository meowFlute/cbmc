/*******************************************************************\

Module: Dyadic Refinement: LSB-Exact Cells for Integer Multiplication

Author: CBMC Contributors

\*******************************************************************/

/// \file
/// LSB-exact slices for integer multiplication (`--dyadic-lsb-cells`).
///
/// Integer multiplication modulo 2^w is 2-adically causal: bit i of a
/// product depends only on bits 0..i of the operands, because reduction
/// modulo 2^k is a ring homomorphism Z_{2^w} -> Z_{2^k}. Hence, for every
/// 0 < k <= w and all operand values,
///   result[0..k) == (op0[0..k) * op1[0..k)) mod 2^k,
/// for signed and unsigned operands alike (two's complement multiplication
/// agrees with unsigned multiplication on the low w bits). Such a lemma is an
/// unconditional fact; it costs O(k^2) gates, and for k = w it is the exact
/// multiplier.
///
/// Dyadic cells (dyadic_interval.h) refine MSB-first; these slices refine
/// LSB-first: refinement happens at the end of the word where the spurious
/// witness disagrees with the exact product.

#ifndef CPROVER_SOLVERS_REFINEMENT_DYADIC_LSB_H
#define CPROVER_SOLVERS_REFINEMENT_DYADIC_LSB_H

#include <util/mp_arith.h>

#include <solvers/prop/literal.h>

#include <cstddef>
#include <optional>

class bv_utilst;

/// Smallest slice width used by the LSB route.
constexpr std::size_t dyadic_lsb_min_slice = 4;

/// Index of the lowest bit in which the raw (packed, in [0, 2^width - 1])
/// values \p a and \p b differ, or nullopt if they agree on all \p width bits.
std::optional<std::size_t> lowest_differing_bit(
  const mp_integer &a,
  const mp_integer &b,
  std::size_t width);

/// k schedule of the LSB route. \p current_k is the width of the widest LSB
/// slice lemma already asserted for this multiplication (0 = none), \p
/// lowest_diff the lowest bit in which the witness result differs from the
/// exact product. Returns 0 if the LSB route is not taken (the caller then
/// uses the MSB dyadic cells), otherwise the new slice width k with
/// current_k < k <= width and lowest_diff < k:
///   - first contact (current_k == 0): taken iff lowest_diff < width / 2
///     (at least 1); k = max(min(4, width), 2^ceil(log2(lowest_diff + 1)));
///   - re-hit (current_k > 0): taken iff lowest_diff < min(width,
///     2 * current_k); k = max(2 * current_k, 2^ceil(log2(lowest_diff + 1)));
/// in both cases capped at width. So k doubles 4 -> 8 -> 16 -> ... -> width.
std::size_t next_lsb_slice_width(
  std::size_t current_k,
  std::size_t lowest_diff,
  std::size_t width);

/// The k literals of (op0[0..k) * op1[0..k)) mod 2^k, built with
/// bv_utilst::multiplier on k-bit slices.
bvt lsb_product_slice(
  bv_utilst &bv_utils,
  const bvt &op0,
  const bvt &op1,
  std::size_t k);

/// Assert the unconditional LSB lemma
///   result[0..k) == (op0[0..k) * op1[0..k)) mod 2^k
/// as permanent clauses. Requires 0 < k <= width of all three vectors.
void add_lsb_product_lemma(
  bv_utilst &bv_utils,
  const bvt &op0,
  const bvt &op1,
  const bvt &result,
  std::size_t k);

#endif // CPROVER_SOLVERS_REFINEMENT_DYADIC_LSB_H
