/*******************************************************************\

Module: Word-level polynomial normal form over Z_{2^w}

Author: Diffblue Ltd.

\*******************************************************************/

/// \file
/// Word-level polynomial normal form over Z_{2^w}
///
/// Soundness rules (see also the class documentation):
/// - Ring terms (signedbv/unsignedbv, width 1..64): +, binary -, unary -, *,
///   shl by a non-negative constant (x * 2^k, 0 for k >= w), constants, and
///   typecasts from a signedbv/unsignedbv of the same or a larger width
///   (Z_{2^w'} -> Z_{2^w} is a ring homomorphism; same width is the identity
///   on bit vectors). All operands of +, -, * must have the result type.
/// - Everything else is an atom. Atoms are hash-consed by a key:
///   * for operators whose bit-blasting is a deterministic function of the
///     operands' bit vectors (see is_deterministic) the key is the operator
///     and type with the supported-type operands replaced by their term ids
///     (operands of other types, e.g. a Boolean `if` condition, stay
///     structural); bitand/bitor/bitxor and floatbv_plus/floatbv_mult (with a
///     valid constant rounding mode) sort those term ids;
///   * for everything else (symbols, division, modulo, array/struct access,
///     nondeterministic values, float division, float ops with a symbolic or
///     invalid rounding mode, ...) the key is the original expression, i.e.
///     exactly the identity that boolbvt's bv_cache uses, so such atoms can
///     never merge more than the baseline does.
/// - Floats are never treated as a ring.
/// - Caps: at most max_monomials monomials and degree max_degree; past a cap
///   the term becomes an atom (keyed by operator and operand term ids, which
///   is sound as + and * are deterministic).

#include "polynomial_normal_form.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/floatbv_expr.h>
#include <util/invariant.h>
#include <util/message.h>
#include <util/std_expr.h>

#include <algorithm>

static const irep_idt ID_polynorm_term = "polynorm_term";

static std::size_t ring_width(const typet &type)
{
  return to_bitvector_type(type).get_width();
}

static std::uint64_t width_mask(std::size_t width)
{
  return width >= 64 ? ~std::uint64_t{0} : (std::uint64_t{1} << width) - 1;
}

bool polynomial_normal_formt::is_supported_type(const typet &type)
{
  return type.id() == ID_signedbv || type.id() == ID_unsignedbv ||
         type.id() == ID_floatbv;
}

bool polynomial_normal_formt::is_ring_type(const typet &type)
{
  if(type.id() != ID_signedbv && type.id() != ID_unsignedbv)
    return false;
  const std::size_t width = ring_width(type);
  return width >= 1 && width <= 64;
}

bool polynomial_normal_formt::is_valid_constant_rounding_mode(
  const exprt &rounding_mode)
{
  if(!rounding_mode.is_constant())
    return false;
  const auto value = numeric_cast<mp_integer>(to_constant_expr(rounding_mode));
  return value.has_value() && *value >= 0 && *value <= 4;
}

static bool is_int_bv_type(const typet &type)
{
  return type.id() == ID_signedbv || type.id() == ID_unsignedbv;
}

static bool all_operands_have_type(const exprt &expr)
{
  for(const auto &op : expr.operands())
    if(op.type() != expr.type())
      return false;
  return true;
}

/// Float operations whose circuit is a deterministic function of the value
/// operands: valid constant rounding mode, value operands of the result type.
static bool is_deterministic_float_op(const exprt &expr)
{
  return expr.type().id() == ID_floatbv && expr.operands().size() == 3 &&
         expr.operands()[0].type() == expr.type() &&
         expr.operands()[1].type() == expr.type() &&
         polynomial_normal_formt::is_valid_constant_rounding_mode(
           expr.operands()[2]);
}

static bool is_commutative_float_op(const exprt &expr)
{
  return (expr.id() == ID_floatbv_plus || expr.id() == ID_floatbv_mult) &&
         is_deterministic_float_op(expr);
}

/// Operators whose bit-blasted circuit is a deterministic function of the
/// bit vectors of their operands (no fresh, unconstrained variables). For
/// these, atoms may be keyed by the normalized operands. Deliberately
/// excluded (keyed structurally): division, modulo and remainder (the
/// divider leaves the result unconstrained for a zero divisor), float
/// division (it uses the integer divider internally), float ops with a
/// symbolic or invalid rounding mode, float typecasts, symbols, nondet,
/// array/struct/byte operations and function applications.
static bool is_deterministic(const exprt &expr)
{
  const irep_idt &id = expr.id();
  if(!polynomial_normal_formt::is_supported_type(expr.type()))
    return false;

  if(expr.type().id() == ID_floatbv)
  {
    return (id == ID_floatbv_plus || id == ID_floatbv_minus ||
            id == ID_floatbv_mult) &&
           is_deterministic_float_op(expr);
  }

  // integer results from here on
  if(
    id == ID_plus || id == ID_minus || id == ID_mult || id == ID_unary_minus ||
    id == ID_bitand || id == ID_bitor || id == ID_bitxor || id == ID_bitnot)
  {
    return !expr.operands().empty() && all_operands_have_type(expr);
  }

  if(id == ID_shl || id == ID_lshr || id == ID_ashr)
  {
    return expr.operands().size() == 2 &&
           expr.operands()[0].type() == expr.type() &&
           is_int_bv_type(expr.operands()[1].type());
  }

  if(id == ID_typecast)
  {
    return expr.operands().size() == 1 &&
           is_int_bv_type(expr.operands()[0].type());
  }

  if(id == ID_if)
  {
    return expr.operands().size() == 3 &&
           expr.operands()[1].type() == expr.type() &&
           expr.operands()[2].type() == expr.type();
  }

  if(id == ID_constant)
    return true;

  return false;
}

exprt polynomial_normal_formt::v6_normalized(const exprt &expr)
{
  auto less = [](const exprt &a, const exprt &b) { return a < b; };
  if(
    (expr.id() == ID_plus || expr.id() == ID_mult) &&
    is_int_bv_type(expr.type()) && all_operands_have_type(expr))
  {
    exprt result = expr;
    std::sort(result.operands().begin(), result.operands().end(), less);
    return result;
  }
  if(is_commutative_float_op(expr))
  {
    exprt result = expr;
    if(result.operands()[1] < result.operands()[0])
      std::swap(result.operands()[0], result.operands()[1]);
    return result;
  }
  return expr;
}

polynomial_normal_formt::term_idt
polynomial_normal_formt::normalize(const exprt &expr)
{
  PRECONDITION(is_supported_type(expr.type()));
  const auto it = memo.find(expr);
  if(it != memo.end())
    return it->second;
  const term_idt id = normalize_rec(expr);
  memo.emplace(expr, id);
  return id;
}

polynomial_normal_formt::term_idt
polynomial_normal_formt::intern_term(const typet &type, polynomialt poly)
{
  auto type_it = type_index.find(type);
  if(type_it == type_index.end())
  {
    type_it = type_index.emplace(type, types.size()).first;
    types.push_back(type);
  }
  auto key = std::make_pair(type_it->second, std::move(poly));
  const auto term_it = term_index.find(key);
  if(term_it != term_index.end())
    return term_it->second;
  const term_idt id = terms.size();
  terms.push_back(key);
  term_index.emplace(std::move(key), id);
  return id;
}

exprt polynomial_normal_formt::placeholder(const exprt &operand)
{
  exprt result(ID_polynorm_term);
  result.set(ID_value, normalize(operand));
  return result;
}

polynomial_normal_formt::term_idt
polynomial_normal_formt::make_atom(const exprt &expr)
{
  exprt key;
  if(is_deterministic(expr))
  {
    key = expr;
    if(is_commutative_float_op(expr))
    {
      key.operands()[0] = placeholder(expr.operands()[0]);
      key.operands()[1] = placeholder(expr.operands()[1]);
      if(
        key.operands()[1].get_size_t(ID_value) <
        key.operands()[0].get_size_t(ID_value))
      {
        std::swap(key.operands()[0], key.operands()[1]);
      }
      // operand 2, the valid constant rounding mode, stays as it is
    }
    else
    {
      for(auto &op : key.operands())
        if(is_supported_type(op.type()))
          op = placeholder(op);

      const irep_idt &id = expr.id();
      const bool commutative = id == ID_bitand || id == ID_bitor ||
                               id == ID_bitxor || id == ID_plus ||
                               id == ID_mult;
      if(commutative && is_int_bv_type(expr.type()))
      {
        // all operands have the result type (is_deterministic), so all are
        // placeholders
        std::sort(
          key.operands().begin(),
          key.operands().end(),
          [](const exprt &a, const exprt &b)
          { return a.get_size_t(ID_value) < b.get_size_t(ID_value); });
      }
    }
  }
  else
  {
    // Structural identity: the same identity bv_cache uses.
    key = expr;
  }

  auto atom_it = atom_index.find(key);
  if(atom_it == atom_index.end())
  {
    atom_it = atom_index.emplace(std::move(key), atoms.size()).first;
    atoms.push_back(expr);
  }

  polynomialt poly;
  poly.emplace(monomialt{{atom_it->second, 1}}, 1);
  return intern_term(expr.type(), std::move(poly));
}

static std::size_t degree(const polynomial_normal_formt::monomialt &m)
{
  std::size_t d = 0;
  for(const auto &factor : m)
    d += factor.second;
  return d;
}

static std::size_t degree(const polynomial_normal_formt::polynomialt &p)
{
  std::size_t d = 0;
  for(const auto &term : p)
    d = std::max(d, degree(term.first));
  return d;
}

bool polynomial_normal_formt::exceeds_caps(const polynomialt &p) const
{
  return p.size() > max_monomials || degree(p) > max_degree;
}

static void add_to(
  polynomial_normal_formt::polynomialt &result,
  const polynomial_normal_formt::polynomialt &p,
  std::uint64_t factor,
  std::uint64_t mask)
{
  for(const auto &term : p)
  {
    const std::uint64_t c = (term.second * factor) & mask;
    if(c == 0)
      continue;
    auto it = result.find(term.first);
    if(it == result.end())
      result.emplace(term.first, c);
    else
    {
      it->second = (it->second + c) & mask;
      if(it->second == 0)
        result.erase(it);
    }
  }
}

static polynomial_normal_formt::monomialt multiply(
  const polynomial_normal_formt::monomialt &a,
  const polynomial_normal_formt::monomialt &b)
{
  polynomial_normal_formt::monomialt result;
  result.reserve(a.size() + b.size());
  auto ia = a.begin(), ib = b.begin();
  while(ia != a.end() || ib != b.end())
  {
    if(ib == b.end() || (ia != a.end() && ia->first < ib->first))
      result.push_back(*ia++);
    else if(ia == a.end() || ib->first < ia->first)
      result.push_back(*ib++);
    else
    {
      result.emplace_back(ia->first, ia->second + ib->second);
      ++ia;
      ++ib;
    }
  }
  return result;
}

std::optional<polynomial_normal_formt::polynomialt>
polynomial_normal_formt::multiply_polynomials(
  const polynomialt &a,
  const polynomialt &b,
  std::uint64_t mask) const
{
  // check the caps before multiplying out
  if(
    degree(a) + degree(b) > max_degree ||
    a.size() * b.size() > 16 * max_monomials)
  {
    return {};
  }
  polynomialt product;
  for(const auto &t1 : a)
    for(const auto &t2 : b)
    {
      polynomialt single;
      single.emplace(multiply(t1.first, t2.first), 1);
      add_to(product, single, t1.second * t2.second, mask);
    }
  if(exceeds_caps(product))
    return {};
  return product;
}

std::optional<polynomial_normal_formt::polynomialt>
polynomial_normal_formt::reduce(const polynomialt &poly, std::size_t width)
{
  const std::uint64_t mask = width_mask(width);
  polynomialt result;
  for(const auto &term : poly)
  {
    polynomialt product;
    if((term.second & mask) != 0)
      product.emplace(monomialt{}, term.second & mask);
    for(const auto &factor : term.first)
    {
      polynomialt f;
      f.emplace(monomialt{{factor.first, 1}}, 1);
      const exprt rep = atoms[factor.first];
      if(
        rep.id() == ID_typecast && rep.operands().size() == 1 &&
        is_int_bv_type(rep.type()) &&
        is_ring_type(to_typecast_expr(rep).op().type()))
      {
        const exprt &op = to_typecast_expr(rep).op();
        const std::size_t w0 = ring_width(op.type());
        if(w0 >= width && w0 < ring_width(rep.type()))
        {
          // An extension (zero or sign) of a value of width w0 >= width:
          // its low `width` bits are those of the operand.
          const term_idt inner = normalize(op);
          auto inner_reduced = reduce(polynomialt(terms[inner].second), width);
          if(inner_reduced.has_value())
            f = std::move(*inner_reduced);
        }
      }
      for(std::size_t i = 0; i < factor.second; ++i)
      {
        auto next = multiply_polynomials(product, f, mask);
        if(!next.has_value())
          return {};
        product = std::move(*next);
      }
    }
    add_to(result, product, 1, mask);
    if(result.size() > max_monomials)
      return {};
  }
  return result;
}

std::optional<polynomial_normal_formt::polynomialt>
polynomial_normal_formt::ring_polynomial(const exprt &expr, bool &cut_by_cap)
{
  const typet &type = expr.type();
  const std::uint64_t mask = width_mask(ring_width(type));
  const irep_idt &id = expr.id();

  if(expr.is_constant())
  {
    const mp_integer value = bvrep2integer(
      to_constant_expr(expr).get_value(), ring_width(type), false);
    polynomialt result;
    const std::uint64_t c = value.to_ulong() & mask;
    if(c != 0)
      result.emplace(monomialt{}, c);
    return result;
  }

  if(
    (id == ID_plus || id == ID_mult) && !expr.operands().empty() &&
    all_operands_have_type(expr))
  {
    std::vector<term_idt> ops;
    for(const auto &op : expr.operands())
      ops.push_back(normalize(op));

    polynomialt result = terms[ops[0]].second;
    for(std::size_t i = 1; i < ops.size(); ++i)
    {
      const polynomialt &p = terms[ops[i]].second;
      if(id == ID_plus)
      {
        add_to(result, p, 1, mask);
        if(result.size() > max_monomials)
        {
          cut_by_cap = true;
          return {};
        }
      }
      else
      {
        auto product = multiply_polynomials(result, p, mask);
        if(!product.has_value())
        {
          cut_by_cap = true;
          return {};
        }
        result = std::move(*product);
      }
    }
    return result;
  }

  if(
    id == ID_minus && expr.operands().size() == 2 &&
    all_operands_have_type(expr))
  {
    const term_idt a = normalize(expr.operands()[0]);
    const term_idt b = normalize(expr.operands()[1]);
    polynomialt result = terms[a].second;
    add_to(result, terms[b].second, mask, mask); // mask == -1 mod 2^w
    return result;
  }

  if(
    id == ID_unary_minus && expr.operands().size() == 1 &&
    all_operands_have_type(expr))
  {
    const term_idt a = normalize(expr.operands()[0]);
    polynomialt result;
    add_to(result, terms[a].second, mask, mask);
    return result;
  }

  if(
    id == ID_shl && expr.operands().size() == 2 &&
    expr.operands()[0].type() == type && expr.operands()[1].is_constant())
  {
    const auto distance =
      numeric_cast<mp_integer>(to_constant_expr(expr.operands()[1]));
    if(!distance.has_value() || *distance < 0)
      return {};
    const term_idt a = normalize(expr.operands()[0]);
    polynomialt result;
    if(*distance >= mp_integer(ring_width(type)))
      return result; // all bits shifted out
    const std::uint64_t factor = std::uint64_t{1}
                                 << numeric_cast_v<std::size_t>(*distance);
    add_to(result, terms[a].second, factor, mask);
    return result;
  }

  if(
    id == ID_typecast && expr.operands().size() == 1 &&
    is_int_bv_type(expr.operands()[0].type()) &&
    ring_width(expr.operands()[0].type()) >= ring_width(type))
  {
    // Same width: identity on the bit vector. Narrower: the ring
    // homomorphism Z_{2^w'} -> Z_{2^w}, i.e. reduce the coefficients. Atoms
    // of the operand have width >= w' >= w and are read mod 2^w.
    // Extension atoms of width >= w are replaced by their operands (reduce).
    // If that hits a cap, keep the atoms: still sound.
    const term_idt a = normalize(expr.operands()[0]);
    auto reduced = reduce(polynomialt(terms[a].second), ring_width(type));
    if(reduced.has_value())
      return reduced;
    polynomialt result;
    add_to(result, terms[a].second, 1, mask);
    return result;
  }

  return {};
}

void polynomial_normal_formt::record_definition(
  const exprt &lhs,
  const exprt &rhs)
{
  if(
    lhs.id() == ID_symbol && lhs.type() == rhs.type() &&
    is_supported_type(lhs.type()))
  {
    definitions.emplace(to_symbol_expr(lhs).identifier(), rhs);
  }
}

exprt polynomial_normal_formt::resolve_definitions(exprt expr) const
{
  // bounded, in case of a (non-SSA) cycle
  for(std::size_t i = 0; i < 1000 && expr.id() == ID_symbol; ++i)
  {
    const auto def = definitions.find(to_symbol_expr(expr).identifier());
    if(def == definitions.end() || def->second.type() != expr.type())
      break;
    expr = def->second;
  }
  return expr;
}

polynomial_normal_formt::term_idt
polynomial_normal_formt::normalize_rec(const exprt &expr)
{
  if(expr.id() == ID_symbol)
  {
    // A symbol with a recorded definition has the definition's normal form
    // (it equals it in every model). A symbol met again while its own
    // definition is being normalized (impossible in SSA) stays an atom.
    const irep_idt &identifier = to_symbol_expr(expr).identifier();
    const auto def = definitions.find(identifier);
    if(
      def != definitions.end() && def->second.type() == expr.type() &&
      resolving.insert(identifier).second)
    {
      const exprt rhs = def->second;
      const term_idt result = normalize(rhs);
      resolving.erase(identifier);
      ++definitions_used;
      return result;
    }
  }

  if(
    expr.id() == ID_if && expr.operands().size() == 3 &&
    expr.operands()[1].type() == expr.type() &&
    expr.operands()[2].type() == expr.type())
  {
    // c ? t : e with t and e of equal normal form is that normal form
    const term_idt t = normalize(expr.operands()[1]);
    if(normalize(expr.operands()[2]) == t)
      return t;
  }

  if(is_ring_type(expr.type()))
  {
    bool cut_by_cap = false;
    auto poly = ring_polynomial(expr, cut_by_cap);
    if(poly.has_value() && exceeds_caps(*poly))
    {
      cut_by_cap = true;
      poly.reset();
    }
    if(poly.has_value())
      return intern_term(expr.type(), std::move(*poly));
    if(cut_by_cap)
      ++capped;
  }
  return make_atom(expr);
}

exprt polynomial_normal_formt::to_expr(term_idt id) const
{
  const typet &type = term_type(id);
  const polynomialt &poly = term_polynomial(id);

  if(!is_ring_type(type))
  {
    // a single atom of the same type
    INVARIANT(
      poly.size() == 1 && poly.begin()->first.size() == 1,
      "non-ring terms are atoms");
    return atoms[poly.begin()->first.front().first];
  }

  exprt::operandst summands;
  for(const auto &term : poly)
  {
    exprt::operandst factors;
    factors.push_back(from_integer(term.second, type));
    for(const auto &factor : term.first)
    {
      const exprt atom =
        typecast_exprt::conditional_cast(atoms[factor.first], type);
      for(std::size_t i = 0; i < factor.second; ++i)
        factors.push_back(atom);
    }
    if(factors.size() == 1)
      summands.push_back(factors.front());
    else
      summands.push_back(multi_ary_exprt(ID_mult, factors, type));
  }

  if(summands.empty())
    return from_integer(0, type);
  if(summands.size() == 1)
    return summands.front();
  return multi_ary_exprt(ID_plus, summands, type);
}

const bvt *polynorm_sharingt::lookup(const exprt &expr)
{
  ++terms_seen;
  const auto id = normal_form.normalize(expr);
  const auto it = cache.find(id);
  if(it == cache.end())
    return nullptr;

  ++hits;
  // K: hits whose v6 key differs from the cached representative's. The v6
  // key of an expression is the expression with each operand replaced by
  // resolve_definitions(operand) (follow SSA symbols to their definitions:
  // boolbvt binds a defined symbol to its definition's literals, so v6's
  // literal-keyed cache sees through them), and then the operands of a
  // top-level commutative operator sorted as patch v6 does (integer +/*,
  // floatbv_plus/floatbv_mult with a valid constant rounding mode). Neither
  // bv_cache nor v6's operand sorting would find these hits. (Approximation:
  // operands that share literals only because of earlier --polynorm hits
  // count as different, as they would for v6.)
  if(v6_key(expr) != v6_key(it->second.representative))
  {
    ++hits_structurally_distinct;
  }
  return &it->second.bv;
}

exprt polynorm_sharingt::v6_key(const exprt &expr) const
{
  exprt key = expr;
  for(auto &op : key.operands())
    op = normal_form.resolve_definitions(op);
  return polynomial_normal_formt::v6_normalized(key);
}

void polynorm_sharingt::store(const exprt &expr, const bvt &bv)
{
  const auto id = normal_form.normalize(expr);
  cache.emplace(id, entryt{bv, expr});
}

void polynorm_sharingt::print_statistics(messaget &log) const
{
  log.status() << "polynorm: terms " << terms_seen << ", cache hits " << hits
               << " (structurally distinct " << hits_structurally_distinct
               << "), atoms " << normal_form.number_of_atoms() << ", capped "
               << normal_form.number_of_capped() << ", defs "
               << normal_form.number_of_definitions_used() << messaget::eom;
}
