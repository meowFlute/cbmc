/*******************************************************************\

Module: Word-level polynomial normal form over Z_{2^w}

Author: Diffblue Ltd.

\*******************************************************************/

/// \file
/// Word-level polynomial normal form over Z_{2^w} (experiment X1,
/// `--polynorm`). Bit-vector terms are mapped to canonical polynomials whose
/// variables are hash-consed "atoms" (the non-ring sub-terms). Two terms with
/// the same type and the same polynomial denote the same function of the
/// atoms, hence the same bit vector, so the flattening can share one circuit.
///
/// The normal form is sound and incomplete: vanishing polynomials (e.g.
/// x*(x+1)*2^(w-1) mod 2^w) are not detected, and large terms are cut off by
/// caps on the number of monomials and the degree.

#ifndef CPROVER_SOLVERS_FLATTENING_POLYNOMIAL_NORMAL_FORM_H
#define CPROVER_SOLVERS_FLATTENING_POLYNOMIAL_NORMAL_FORM_H

#include <util/expr.h>
#include <util/mp_arith.h>

#include <solvers/prop/literal.h>

#include <cstdint>
#include <map>
#include <optional>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class messaget;

class polynomial_normal_formt
{
public:
  using term_idt = std::size_t;
  using atom_idt = std::size_t;
  /// Sorted by atom id, exponents >= 1.
  using monomialt = std::vector<std::pair<atom_idt, std::size_t>>;
  /// Coefficients are kept reduced mod 2^w and non-zero. For terms that are
  /// not in the ring (floats, bit vectors wider than 64 bits) the polynomial
  /// is the single atom with coefficient 1.
  using polynomialt = std::map<monomialt, std::uint64_t>;

  explicit polynomial_normal_formt(
    std::size_t max_monomials = 256,
    std::size_t max_degree = 4)
    : max_monomials(max_monomials), max_degree(max_degree)
  {
  }

  /// signedbv, unsignedbv or floatbv: the types that get a term id.
  static bool is_supported_type(const typet &);

  /// signedbv/unsignedbv of width 1..64: the types handled as a ring.
  static bool is_ring_type(const typet &);

  /// Normalize \p expr (of supported type). Memoized per expression, so the
  /// cost is linear in the size of the expression DAG.
  term_idt normalize(const exprt &expr);

  /// Record that the symbol \p lhs equals \p rhs in every model (an
  /// unconditional top-level equality, as bound by
  /// boolbvt::boolbv_set_equality_to_true). Normalizing the symbol later
  /// yields the normal form of \p rhs. The first definition of an
  /// identifier wins. A symbol that was normalized (as an atom) before its
  /// definition was recorded keeps that key: incomplete, but sound.
  void record_definition(const exprt &lhs, const exprt &rhs);

  /// Follow recorded definitions while \p expr is a defined symbol.
  exprt resolve_definitions(exprt expr) const;

  /// Number of symbols whose normal form was taken from their definition.
  std::size_t number_of_definitions_used() const
  {
    return definitions_used;
  }

  /// Rebuild an expression equivalent to the normal form of a term
  /// (used by the unit tests).
  exprt to_expr(term_idt) const;

  const typet &term_type(term_idt id) const
  {
    return types[terms[id].first];
  }

  const polynomialt &term_polynomial(term_idt id) const
  {
    return terms[id].second;
  }

  std::size_t number_of_atoms() const
  {
    return atoms.size();
  }

  std::size_t number_of_terms() const
  {
    return terms.size();
  }

  /// Number of ring terms that exceeded a cap and became atoms.
  std::size_t number_of_capped() const
  {
    return capped;
  }

  /// The expression with the operands of a top-level commutative operator
  /// sorted, as patch v6 does: integer + and * whose operands all have the
  /// result type, and floatbv_plus / floatbv_mult with a valid constant
  /// rounding mode (value operands only). Anything else is returned as is.
  static exprt v6_normalized(const exprt &);

  /// True if \p rounding_mode is a constant with value 0..4. Float circuits
  /// introduce fresh, unconstrained bits for other rounding-mode values.
  static bool is_valid_constant_rounding_mode(const exprt &rounding_mode);

  /// `--polynorm-shifts`: normalize right shifts by constants with the
  /// quotient/remainder rule (see shift_polynomial in the .cpp). Must be
  /// called before the first normalize.
  void enable_shifts()
  {
    shifts = true;
  }

  bool shifts_enabled() const
  {
    return shifts;
  }

  /// Counters of the --polynorm-shifts rule
  struct shift_statisticst
  {
    /// ashr/lshr by a constant 1 <= s < w considered
    std::size_t seen = 0;
    /// rewritten as P + k (floor of the remainder is constant)
    std::size_t floor_constant = 0;
    /// rewritten as P + k0 + (k1 - k0) * M with a 0/1-valued M
    std::size_t floor_bit = 0;
    /// atoms split as 2^j * (a >> j) + (a & (2^j - 1)) in rewritten shifts
    std::size_t atoms_split = 0;
    /// operand range not within the shift's window (may wrap): kept as atom
    std::size_t kept_range = 0;
    /// floor of the remainder not expressible: kept as atom
    std::size_t kept_remainder = 0;
  };

  const shift_statisticst &shift_statistics() const
  {
    return shift_stats;
  }

  /// Closed integer interval
  struct intervalt
  {
    mp_integer lo, hi;
  };

  /// An interval containing the value of the integer-typed \p expr read in
  /// its own type (signed or unsigned), from widths, extensions, masks with
  /// constants and right shifts by constants (used by --polynorm-shifts).
  intervalt expr_range(const exprt &expr) const;

private:
  const std::size_t max_monomials;
  const std::size_t max_degree;
  std::size_t capped = 0;

  bool shifts = false;
  shift_statisticst shift_stats;
  /// nesting depth of shift_polynomial (bounds the recursion of splits)
  std::size_t shift_depth = 0;

  std::unordered_map<exprt, term_idt, irep_hash> memo;

  // symbol identifier -> defining expression (see record_definition)
  std::unordered_map<irep_idt, exprt> definitions;
  // identifiers whose definition is being normalized (cycle guard)
  std::unordered_set<irep_idt> resolving;
  std::size_t definitions_used = 0;

  // types are interned so that terms can be keyed by (type id, polynomial)
  std::vector<typet> types;
  std::unordered_map<typet, std::size_t, irep_hash> type_index;

  std::vector<std::pair<std::size_t, polynomialt>> terms;
  std::map<std::pair<std::size_t, polynomialt>, term_idt> term_index;

  /// atom id -> representative (the first expression seen with that key)
  std::vector<exprt> atoms;
  /// atom key -> atom id; see make_atom for what a key is
  std::unordered_map<exprt, atom_idt, irep_hash> atom_index;

  term_idt normalize_rec(const exprt &expr);
  /// The polynomial of a ring term, or nothing if \p expr is not a ring
  /// operation (or a cap was hit; then \p cut_by_cap is set).
  std::optional<polynomialt>
  ring_polynomial(const exprt &expr, bool &cut_by_cap);
  term_idt make_atom(const exprt &expr);
  std::optional<polynomialt> multiply_polynomials(
    const polynomialt &,
    const polynomialt &,
    std::uint64_t mask) const;
  /// Reduce a polynomial mod 2^width, replacing atoms that are zero or sign
  /// extensions of a value of width >= \p width by that value's polynomial.
  /// Nothing if a cap is hit.
  std::optional<polynomialt> reduce(const polynomialt &, std::size_t width);
  term_idt intern_term(const typet &type, polynomialt poly);
  exprt placeholder(const exprt &operand);

  bool exceeds_caps(const polynomialt &) const;

  /// --polynorm-shifts: the polynomial of `op >> s` (ashr or lshr by a
  /// constant), or nothing if the rule does not apply.
  std::optional<polynomialt> shift_polynomial(const exprt &expr);
  /// Interval of the integer that atom \p atom stands for in a polynomial
  /// of width \p width (a representative of its value mod 2^width).
  intervalt atom_range(atom_idt atom, std::size_t width) const;
  intervalt monomial_range(const monomialt &, std::size_t width) const;
  /// The expressions (a >> j, a & (2^j - 1)) of the split of atom \p atom
  /// in a polynomial of type \p type, or nothing if the atom is not split.
  std::optional<std::pair<exprt, exprt>>
  split_atom(atom_idt atom, const typet &type, std::size_t j) const;
};

/// The sharing cache used by boolbvt::convert_bv under `--polynorm`.
class polynorm_sharingt
{
public:
  /// True for the expressions the hook handles (signedbv, unsignedbv and
  /// floatbv terms).
  /// Symbols are excluded: their literals come from boolbvt's map (which
  /// already binds a defined SSA symbol to its definition's literals), so a
  /// "hit" on a symbol would only re-find its own definition.
  static bool applies(const exprt &expr)
  {
    return expr.id() != ID_symbol &&
           polynomial_normal_formt::is_supported_type(expr.type());
  }

  /// Returns the literals of an already converted term with the same normal
  /// form as \p expr, or nullptr.
  const bvt *lookup(const exprt &expr);

  /// Record the fully converted literals of \p expr (no-op if its normal
  /// form already has an entry).
  void store(const exprt &expr, const bvt &bv);

  /// `polynorm: terms N, cache hits H (structurally distinct K), atoms A,
  /// capped C, defs D`; see the definition of the counters in the .cpp.
  void print_statistics(messaget &log) const;

  /// `--polynorm-debug`: record the structurally distinct hits (K) and list
  /// them in print_statistics.
  void enable_debug()
  {
    debug = true;
  }

  polynomial_normal_formt normal_form;

private:
  struct entryt
  {
    bvt bv;
    exprt representative;
  };
  std::unordered_map<polynomial_normal_formt::term_idt, entryt> cache;

  exprt v6_key(const exprt &) const;

  std::size_t terms_seen = 0;
  std::size_t hits = 0;
  std::size_t hits_structurally_distinct = 0;

  bool debug = false;
  /// --polynorm-debug: (expression, cached representative) of the first
  /// K hits
  std::vector<std::pair<exprt, exprt>> k_hits;
};

#endif // CPROVER_SOLVERS_FLATTENING_POLYNOMIAL_NORMAL_FORM_H
