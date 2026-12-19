/*******************************************************************\

Module: Dyadic Refinement: LSB-Exact Cells for Integer Multiplication

Author: CBMC Contributors

\*******************************************************************/

/// \file
/// LSB-exact slices for integer multiplication (`--dyadic-lsb-cells`).

#include "dyadic_lsb.h"

#include <util/bitvector_types.h>
#include <util/invariant.h>

#include <solvers/flattening/bv_utils.h>

#include "bv_refinement.h"
#include "dyadic_interval.h"

#include <algorithm>

std::optional<std::size_t> lowest_differing_bit(
  const mp_integer &a,
  const mp_integer &b,
  std::size_t width)
{
  PRECONDITION(a >= 0 && b >= 0);
  mp_integer x = a, y = b;
  for(std::size_t i = 0; i < width; ++i)
  {
    if((x % 2) != (y % 2))
      return i;
    x /= 2;
    y /= 2;
  }
  return {};
}

static std::size_t ceil_pow2(std::size_t n)
{
  std::size_t p = 1;
  while(p < n)
    p *= 2;
  return p;
}

std::size_t next_lsb_slice_width(
  std::size_t current_k,
  std::size_t lowest_diff,
  std::size_t width)
{
  PRECONDITION(width > 0);
  PRECONDITION(lowest_diff < width);

  const std::size_t window = current_k == 0
                               ? std::max<std::size_t>(1, width / 2)
                               : std::min(width, 2 * current_k);
  if(lowest_diff >= window)
    return 0;

  const std::size_t floor_k =
    current_k == 0 ? std::min(width, dyadic_lsb_min_slice) : 2 * current_k;
  const std::size_t k =
    std::min(width, std::max(floor_k, ceil_pow2(lowest_diff + 1)));
  POSTCONDITION(k > current_k && k > lowest_diff && k <= width);
  return k;
}

bvt lsb_product_slice(
  bv_utilst &bv_utils,
  const bvt &op0,
  const bvt &op1,
  std::size_t k)
{
  PRECONDITION(k > 0 && k <= op0.size() && k <= op1.size());
  // Low bits of a product are the same for signed and unsigned operands, so
  // an unsigned k-bit multiplier computes them.
  return bv_utils.multiplier(
    bv_utilst::extract_lsb(op0, k),
    bv_utilst::extract_lsb(op1, k),
    bv_utilst::representationt::UNSIGNED);
}

void add_lsb_product_lemma(
  bv_utilst &bv_utils,
  const bvt &op0,
  const bvt &op1,
  const bvt &result,
  std::size_t k)
{
  PRECONDITION(k > 0 && k <= result.size());
  const bvt slice = lsb_product_slice(bv_utils, op0, op1, k);
  CHECK_RETURN(slice.size() == k);
  // An unconditional fact: permanent clauses, no activation literal.
  bv_utils.set_equal(bv_utilst::extract_lsb(result, k), slice);
}

std::size_t bv_refinementt::lsb_refinement_width(
  const approximationt &a,
  const mp_integer &exact_raw,
  std::size_t width) const
{
  if(!config_.dyadic_lsb_cells || a.expr.id() != ID_mult)
    return 0;
  const auto diff = lowest_differing_bit(exact_raw, a.result_value, width);
  if(!diff.has_value())
    return 0;
  return next_lsb_slice_width(a.lsb_k, *diff, width);
}

void bv_refinementt::emit_lsb_lemma(approximationt &a, std::size_t k)
{
  PRECONDITION(k > a.lsb_k && k < a.result_bv.size());
  add_lsb_product_lemma(bv_utils, a.op0_bv, a.op1_bv, a.result_bv, k);
  a.lsb_k = k;
  a.lsb_lemmas++;
  progress = true;
  log.status() << "Found spurious '" << a.as_string()
               << "' (dyadic LSB slice k=" << k << ", lsb lemmas "
               << a.lsb_lemmas << ")" << messaget::eom;
}
