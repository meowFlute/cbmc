/*******************************************************************\

Module: Dyadic Refinement: IEEE Class Lemmas

Author: CBMC Contributors

\*******************************************************************/

/// \file
/// Exact IEEE 754 class and sign lemmas for abstracted floating-point
/// operations (`--dyadic-class-lemmas`).
///
/// When the dyadic refinement abstracts a floatbv plus/minus/mult/div, the
/// result bits start out unconstrained. The behaviour of the operation on
/// the IEEE classes (NaN, infinity, zero, finite non-zero) and on signs is
/// a small finite table that is cheap to state exactly. These lemmas state
/// it up front, over class literals that float_utilst builds from the
/// existing operand and result bit vectors. Every lemma is an implication
/// that the exact circuit (float_utilst::add_sub/mul/div with the same
/// rounding-mode vector) satisfies for all operand values and all
/// rounding-mode values, so asserting them is sound; this is checked
/// exhaustively for binary16 by a SAT query in the unit tests.

#ifndef CPROVER_SOLVERS_REFINEMENT_FLOAT_CLASS_LEMMAS_H
#define CPROVER_SOLVERS_REFINEMENT_FLOAT_CLASS_LEMMAS_H

#include <util/irep.h>

#include <solvers/prop/literal.h>

#include <vector>

class ieee_float_spect;
class propt;

/// Build the class/sign lemmas of `result = op0 <op_id> op1` where op_id is
/// one of ID_floatbv_plus, ID_floatbv_minus, ID_floatbv_mult, ID_floatbv_div
/// and \p rm is the rounding-mode bit vector of the operation (empty means
/// round-to-nearest-even). Returns one literal per lemma; each must be
/// asserted true by the caller. Returns an empty vector for other op_ids.
/// The gates defining the literals are added to \p prop.
std::vector<literalt> float_class_lemmas(
  propt &prop,
  const ieee_float_spect &spec,
  const irep_idt &op_id,
  const bvt &op0,
  const bvt &op1,
  const bvt &rm,
  const bvt &result);

#endif // CPROVER_SOLVERS_REFINEMENT_FLOAT_CLASS_LEMMAS_H
