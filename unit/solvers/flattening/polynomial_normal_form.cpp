/*******************************************************************\

Module: Unit tests for polynomial_normal_formt (--polynorm)

Author: Diffblue Ltd.

\*******************************************************************/

/// \file
/// Unit tests for the word-level polynomial normal form over Z_{2^w}

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/floatbv_expr.h>
#include <util/ieee_float.h>
#include <util/namespace.h>
#include <util/replace_symbol.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <solvers/flattening/polynomial_normal_form.h>
#include <testing-utils/use_catch.h>

#include <map>
#include <random>

namespace
{
class random_exprt
{
public:
  explicit random_exprt(std::uint64_t seed) : rng(seed)
  {
  }

  std::mt19937_64 rng;

  /// Defined (SSA-style) symbols that leaves may also use.
  std::vector<symbol_exprt> defined;

  std::uint64_t below(std::uint64_t n)
  {
    return std::uniform_int_distribution<std::uint64_t>(0, n - 1)(rng);
  }

  static typet int_type(std::size_t width, bool is_signed)
  {
    if(is_signed)
      return signedbv_typet(width);
    return unsignedbv_typet(width);
  }

  /// Three symbols per type: x, y, z.
  static symbol_exprt symbol(std::size_t i, const typet &type)
  {
    const std::string name =
      std::string(1, "xyz"[i]) + "_" + type.id_string() + "_" +
      std::to_string(to_bitvector_type(type).get_width());
    return symbol_exprt(name, type);
  }

  exprt constant(const typet &type)
  {
    static const std::int64_t small[] = {0, 1, 2, 3, 7, -1, -2, 255, 256};
    if(below(3) == 0)
      return from_integer(mp_integer(rng() >> below(64)), type);
    return from_integer(small[below(sizeof(small) / sizeof(small[0]))], type);
  }

  exprt leaf(const typet &type)
  {
    if(below(4) == 0)
      return constant(type);
    if(!defined.empty() && below(2) == 0)
    {
      const symbol_exprt &d = defined[below(defined.size())];
      if(d.type() == type)
        return d;
    }
    return symbol(below(3), type);
  }

  /// atom-producing operators allowed iff \p with_atoms
  exprt gen(const typet &type, std::size_t depth, bool with_atoms = true)
  {
    const std::size_t width = to_bitvector_type(type).get_width();
    if(depth == 0 || below(5) == 0)
      return leaf(type);
    const std::size_t choice = below(with_atoms ? 16 : 9);
    switch(choice)
    {
    case 0:
    case 1:
      return plus_exprt(
        gen(type, depth - 1, with_atoms), gen(type, depth - 1, with_atoms));
    case 2:
      return minus_exprt(
        gen(type, depth - 1, with_atoms), gen(type, depth - 1, with_atoms));
    case 3:
      return unary_minus_exprt(gen(type, depth - 1, with_atoms));
    case 4:
    case 5:
      return mult_exprt(
        gen(type, depth - 1, with_atoms), gen(type, depth - 1, with_atoms));
    case 6:
      return shl_exprt(
        gen(type, depth - 1, with_atoms),
        from_integer(below(width + 3), unsignedbv_typet(32)));
    case 7:
    {
      // typecast from a same-width or wider type (ring homomorphism)
      static const std::size_t widths[] = {8, 16, 32, 64};
      std::size_t w2 = widths[below(4)];
      if(w2 < width)
        w2 = width;
      return typecast_exprt(
        gen(int_type(w2, below(2)), depth - 1, with_atoms), type);
    }
    case 8:
      return multi_ary_exprt(
        ID_plus,
        {gen(type, depth - 1, with_atoms),
         gen(type, depth - 1, with_atoms),
         gen(type, depth - 1, with_atoms)},
        type);
    // atom-producing operators
    case 9:
      return lshr_exprt(
        gen(type, depth - 1), from_integer(below(width), unsignedbv_typet(32)));
    case 10:
      return bitand_exprt(gen(type, depth - 1), gen(type, depth - 1));
    case 11:
      return bitxor_exprt(gen(type, depth - 1), gen(type, depth - 1));
    case 12:
    {
      // zero or sign extension from a narrower type
      if(width == 8)
        return leaf(type);
      const std::size_t w2 = width / 2;
      return typecast_exprt(gen(int_type(w2, below(2)), depth - 1), type);
    }
    case 13:
      return if_exprt(
        equal_exprt(gen(type, depth - 1), gen(type, depth - 1)),
        gen(type, depth - 1),
        gen(type, depth - 1));
    case 14:
      return ashr_exprt(
        gen(type, depth - 1), from_integer(below(width), unsignedbv_typet(32)));
    case 15:
    {
      // division by a non-zero constant: structural atom
      exprt divisor = constant(type);
      if(divisor == 0)
        divisor = from_integer(3, type);
      return div_exprt(gen(type, depth - 1), divisor);
    }
    }
    UNREACHABLE;
  }

  /// Substitute random constants for all symbols that may occur.
  replace_symbolt assignment()
  {
    replace_symbolt result;
    for(std::size_t w : {4, 8, 16, 32, 64})
      for(bool s : {false, true})
      {
        const typet t = int_type(w, s);
        for(std::size_t i = 0; i < 3; ++i)
          result.insert(symbol(i, t), constant(t));
      }
    return result;
  }
};

exprt evaluate(
  exprt expr,
  const replace_symbolt &assignment,
  const namespacet &ns)
{
  assignment(expr);
  exprt result = simplify_expr(expr, ns);
  INVARIANT(result.is_constant(), "evaluation yields a constant");
  return result;
}
} // namespace

TEST_CASE(
  "polynomial normal form: random differential",
  "[core][solvers][flattening][polynorm]")
{
  symbol_tablet symbol_table;
  const namespacet ns(symbol_table);
  random_exprt gen(42);

  std::size_t checks = 0;
  for(std::size_t width : {8, 16, 32, 64})
  {
    for(std::size_t i = 0; i < 40; ++i)
    {
      polynomial_normal_formt nf;
      const typet type = random_exprt::int_type(width, i % 2 == 0);
      const exprt e = gen.gen(type, 5);
      const exprt normal = nf.to_expr(nf.normalize(e));
      REQUIRE(normal.type() == e.type());
      for(std::size_t j = 0; j < 200; ++j)
      {
        const replace_symbolt assignment = gen.assignment();
        const exprt v1 = evaluate(e, assignment, ns);
        const exprt v2 = evaluate(normal, assignment, ns);
        if(v1 != v2)
        {
          INFO("expr: " << e.pretty());
          INFO("normal form: " << normal.pretty());
          REQUIRE(v1 == v2);
        }
        ++checks;
      }
    }
  }
  REQUIRE(checks == 4 * 40 * 200);
}

TEST_CASE(
  "polynomial normal form: equal keys agree",
  "[core][solvers][flattening][polynorm]")
{
  symbol_tablet symbol_table;
  const namespacet ns(symbol_table);
  random_exprt gen(4711);

  std::size_t nontrivial_groups = 0;
  for(std::size_t width : {8, 16, 32, 64})
  {
    polynomial_normal_formt nf;
    const typet type = random_exprt::int_type(width, width == 16);
    std::map<polynomial_normal_formt::term_idt, std::vector<exprt>> groups;
    for(std::size_t i = 0; i < 1500; ++i)
    {
      const exprt e = gen.gen(type, 3);
      auto &group = groups[nf.normalize(e)];
      if(std::find(group.begin(), group.end(), e) == group.end())
        group.push_back(e);
    }
    for(const auto &group : groups)
    {
      if(group.second.size() < 2)
        continue;
      ++nontrivial_groups;
      for(std::size_t j = 0; j < 10; ++j)
      {
        const replace_symbolt assignment = gen.assignment();
        const exprt v0 = evaluate(group.second.front(), assignment, ns);
        for(const exprt &other : group.second)
        {
          const exprt v = evaluate(other, assignment, ns);
          if(v != v0)
          {
            INFO("a: " << group.second.front().pretty());
            INFO("b: " << other.pretty());
            REQUIRE(v == v0);
          }
        }
      }
    }
  }
  // the test is only meaningful if structurally distinct terms collide
  REQUIRE(nontrivial_groups > 50);
}

TEST_CASE(
  "polynomial normal form: known identities",
  "[core][solvers][flattening][polynorm]")
{
  polynomial_normal_formt nf;
  const unsignedbv_typet u32(32);
  const signedbv_typet s64(64);
  const unsignedbv_typet u16(16);
  const symbol_exprt a("a", u32), b("b", u32), c("c", u32);

  auto same = [&nf](const exprt &x, const exprt &y)
  { return nf.normalize(x) == nf.normalize(y); };

  // commutativity
  REQUIRE(same(mult_exprt(a, b), mult_exprt(b, a)));
  REQUIRE(same(plus_exprt(a, b), plus_exprt(b, a)));
  // the foc_02l shape: (int64)a * (int64)b == (int64)b * (int64)a
  const symbol_exprt sa("sa", signedbv_typet(32)), sb("sb", signedbv_typet(32));
  REQUIRE(same(
    mult_exprt(typecast_exprt(sa, s64), typecast_exprt(sb, s64)),
    mult_exprt(typecast_exprt(sb, s64), typecast_exprt(sa, s64))));
  // associativity
  REQUIRE(
    same(mult_exprt(mult_exprt(a, b), c), mult_exprt(a, mult_exprt(b, c))));
  REQUIRE(
    same(plus_exprt(plus_exprt(a, b), c), plus_exprt(a, plus_exprt(b, c))));
  // distributivity
  REQUIRE(same(
    mult_exprt(a, plus_exprt(b, c)),
    plus_exprt(mult_exprt(a, b), mult_exprt(a, c))));
  // (a+b)^2 = a^2 + 2ab + b^2
  REQUIRE(same(
    mult_exprt(plus_exprt(a, b), plus_exprt(a, b)),
    multi_ary_exprt(
      ID_plus,
      {mult_exprt(a, a),
       mult_exprt(from_integer(2, u32), mult_exprt(a, b)),
       mult_exprt(b, b)},
      u32)));
  // a - a = 0, a + (-a) = 0, a << 3 = 8a, a << 32 = 0
  REQUIRE(same(minus_exprt(a, a), from_integer(0, u32)));
  REQUIRE(same(plus_exprt(a, unary_minus_exprt(a)), from_integer(0, u32)));
  REQUIRE(same(
    shl_exprt(a, from_integer(3, u32)), mult_exprt(from_integer(8, u32), a)));
  REQUIRE(same(shl_exprt(a, from_integer(32, u32)), from_integer(0, u32)));
  // truncation of products: (u16)(a*b) == (u16)((u16)a * (u16)b)
  REQUIRE(same(
    typecast_exprt(mult_exprt(a, b), u16),
    typecast_exprt(
      mult_exprt(typecast_exprt(a, u16), typecast_exprt(b, u16)), u16)));
  // and with the operands extended again, as C's integer promotion does in
  // trunc_hom.c: (u32)(u16)a is an extension atom, whose low 16 bits are
  // those of (u16)a, so truncating to u16 substitutes it
  REQUIRE(same(
    typecast_exprt(mult_exprt(a, b), u16),
    typecast_exprt(
      mult_exprt(
        typecast_exprt(typecast_exprt(a, u16), signedbv_typet(32)),
        typecast_exprt(typecast_exprt(b, u16), signedbv_typet(32))),
      u16)));
  REQUIRE(same(
    typecast_exprt(typecast_exprt(mult_exprt(a, b), u16), u32),
    typecast_exprt(
      typecast_exprt(
        mult_exprt(
          typecast_exprt(typecast_exprt(a, u16), u32),
          typecast_exprt(typecast_exprt(b, u16), u32)),
        u16),
      u32)));
  // but not when truncating to a width above the extended value's width
  REQUIRE_FALSE(same(
    typecast_exprt(mult_exprt(a, b), u16),
    typecast_exprt(
      mult_exprt(
        typecast_exprt(typecast_exprt(a, unsignedbv_typet(8)), u32),
        typecast_exprt(typecast_exprt(b, unsignedbv_typet(8)), u32)),
      u16)));
  // signed/unsigned of the same width are the same ring
  REQUIRE(same(
    typecast_exprt(
      mult_exprt(
        typecast_exprt(a, signedbv_typet(32)),
        typecast_exprt(b, signedbv_typet(32))),
      u32),
    mult_exprt(a, b)));
  // commutative atoms: bitand, and operands normalized inside atoms
  REQUIRE(same(bitand_exprt(a, b), bitand_exprt(b, a)));
  REQUIRE(
    same(bitxor_exprt(mult_exprt(a, b), c), bitxor_exprt(c, mult_exprt(b, a))));
  REQUIRE(same(
    lshr_exprt(plus_exprt(a, b), from_integer(1, u32)),
    lshr_exprt(plus_exprt(b, a), from_integer(1, u32))));

  // floats: commutativity with the same valid constant rounding mode
  const floatbv_typet f32 = ieee_float_spect::single_precision().to_type();
  const symbol_exprt fa("fa", f32), fb("fb", f32);
  const exprt rne = from_integer(0, signedbv_typet(32));
  REQUIRE(same(
    ieee_float_op_exprt(fa, ID_floatbv_mult, fb, rne),
    ieee_float_op_exprt(fb, ID_floatbv_mult, fa, rne)));
  REQUIRE(same(
    ieee_float_op_exprt(fa, ID_floatbv_plus, fb, rne),
    ieee_float_op_exprt(fb, ID_floatbv_plus, fa, rne)));
}

TEST_CASE(
  "polynomial normal form: known non-identities",
  "[core][solvers][flattening][polynorm]")
{
  polynomial_normal_formt nf;
  const unsignedbv_typet u32(32);
  const symbol_exprt a("a", u32), b("b", u32), c("c", u32);
  auto same = [&nf](const exprt &x, const exprt &y)
  { return nf.normalize(x) == nf.normalize(y); };

  REQUIRE_FALSE(same(minus_exprt(a, b), minus_exprt(b, a)));
  REQUIRE_FALSE(same(div_exprt(a, b), div_exprt(b, a)));
  REQUIRE_FALSE(same(mult_exprt(a, b), plus_exprt(a, b)));
  REQUIRE_FALSE(same(lshr_exprt(a, b), lshr_exprt(b, a)));
  REQUIRE_FALSE(same(a, symbol_exprt("a", signedbv_typet(32))));
  // the zero extension (u32)(u16)a is not a
  REQUIRE_FALSE(
    same(typecast_exprt(typecast_exprt(a, unsignedbv_typet(16)), u32), a));
  // division is keyed structurally: no normalization inside
  REQUIRE_FALSE(
    same(div_exprt(plus_exprt(a, b), c), div_exprt(plus_exprt(b, a), c)));
  REQUIRE_FALSE(
    same(mod_exprt(mult_exprt(a, b), c), mod_exprt(mult_exprt(b, a), c)));
  // vanishing polynomial (sound incompleteness): 2^31 * a * (a + 1) == 0
  // holds in Z_{2^32} but is not detected
  REQUIRE_FALSE(same(
    mult_exprt(
      from_integer(0x80000000u, u32),
      mult_exprt(a, plus_exprt(a, from_integer(1, u32)))),
    from_integer(0, u32)));

  // floats
  const floatbv_typet f32 = ieee_float_spect::single_precision().to_type();
  const symbol_exprt fa("fa", f32), fb("fb", f32), fc("fc", f32);
  const signedbv_typet rm_type(32);
  const exprt rne = from_integer(0, rm_type);
  const exprt rtz = from_integer(3, rm_type);
  auto fop = [&](const exprt &x, irep_idt id, const exprt &y, const exprt &rm)
  { return ieee_float_op_exprt(x, id, y, rm); };

  // associativity of float addition and multiplication
  REQUIRE_FALSE(same(
    fop(fop(fa, ID_floatbv_plus, fb, rne), ID_floatbv_plus, fc, rne),
    fop(fa, ID_floatbv_plus, fop(fb, ID_floatbv_plus, fc, rne), rne)));
  REQUIRE_FALSE(same(
    fop(fop(fa, ID_floatbv_mult, fb, rne), ID_floatbv_mult, fc, rne),
    fop(fa, ID_floatbv_mult, fop(fb, ID_floatbv_mult, fc, rne), rne)));
  // no ring laws for floats: a*(b+c) vs a*b + a*c
  REQUIRE_FALSE(same(
    fop(fa, ID_floatbv_mult, fop(fb, ID_floatbv_plus, fc, rne), rne),
    fop(
      fop(fa, ID_floatbv_mult, fb, rne),
      ID_floatbv_plus,
      fop(fa, ID_floatbv_mult, fc, rne),
      rne)));
  // non-commutative float ops
  REQUIRE_FALSE(same(
    fop(fa, ID_floatbv_minus, fb, rne), fop(fb, ID_floatbv_minus, fa, rne)));
  REQUIRE_FALSE(
    same(fop(fa, ID_floatbv_div, fb, rne), fop(fb, ID_floatbv_div, fa, rne)));
  // different rounding modes
  REQUIRE_FALSE(
    same(fop(fa, ID_floatbv_plus, fb, rne), fop(fa, ID_floatbv_plus, fb, rtz)));
  REQUIRE_FALSE(
    same(fop(fa, ID_floatbv_mult, fb, rne), fop(fb, ID_floatbv_mult, fa, rtz)));
  // symbolic or invalid rounding mode: structural, so not commuted
  const symbol_exprt rm("rm", rm_type);
  REQUIRE_FALSE(
    same(fop(fa, ID_floatbv_mult, fb, rm), fop(fb, ID_floatbv_mult, fa, rm)));
  const exprt invalid = from_integer(7, rm_type);
  REQUIRE_FALSE(same(
    fop(fa, ID_floatbv_plus, fb, invalid),
    fop(fb, ID_floatbv_plus, fa, invalid)));

  // caps: degree 5 becomes an atom (and is counted)
  const std::size_t capped_before = nf.number_of_capped();
  const exprt a5 =
    mult_exprt(mult_exprt(mult_exprt(a, a), mult_exprt(a, a)), a);
  nf.normalize(a5);
  REQUIRE(nf.number_of_capped() == capped_before + 1);
  REQUIRE(nf.term_polynomial(nf.normalize(a5)).size() == 1);
  // the capped atom is keyed by its (sorted) operand terms: a commuted
  // product shares, which is sound as * is commutative ...
  REQUIRE(
    same(a5, mult_exprt(a, mult_exprt(mult_exprt(a, a), mult_exprt(a, a)))));
  // ... but a regrouped one does not (incompleteness past the cap)
  REQUIRE_FALSE(
    same(a5, mult_exprt(mult_exprt(mult_exprt(a, a), a), mult_exprt(a, a))));
}

TEST_CASE(
  "polynomial normal form: v6 normalization",
  "[core][solvers][flattening][polynorm]")
{
  const unsignedbv_typet u32(32);
  const symbol_exprt a("a", u32), b("b", u32), c("c", u32);
  REQUIRE(
    polynomial_normal_formt::v6_normalized(mult_exprt(a, b)) ==
    polynomial_normal_formt::v6_normalized(mult_exprt(b, a)));
  REQUIRE(
    polynomial_normal_formt::v6_normalized(minus_exprt(a, b)) !=
    polynomial_normal_formt::v6_normalized(minus_exprt(b, a)));
  REQUIRE(
    polynomial_normal_formt::v6_normalized(mult_exprt(a, plus_exprt(b, c))) !=
    polynomial_normal_formt::v6_normalized(mult_exprt(a, plus_exprt(c, b))));
}

TEST_CASE(
  "polynomial normal form: SSA definitions",
  "[core][solvers][flattening][polynorm]")
{
  symbol_tablet symbol_table;
  const namespacet ns(symbol_table);
  random_exprt gen(2718);

  std::size_t nontrivial_groups = 0;
  std::size_t definitions_used = 0;
  for(std::size_t width : {8, 16, 32, 64})
  {
    for(std::size_t round = 0; round < 5; ++round)
    {
      polynomial_normal_formt nf;
      const typet type = random_exprt::int_type(width, round % 2 == 1);
      gen.defined.clear();

      // a chain d0 = e0(x, y, z); d1 = e1(d0, x, y, z); ...
      std::vector<std::pair<symbol_exprt, exprt>> chain;
      for(std::size_t i = 0; i < 4; ++i)
      {
        const symbol_exprt d("d" + std::to_string(i), type);
        exprt rhs = gen.gen(type, 3);
        nf.record_definition(d, rhs);
        chain.emplace_back(d, rhs);
        gen.defined.push_back(d);
      }

      auto full_assignment = [&]()
      {
        replace_symbolt assignment = gen.assignment();
        for(const auto &def : chain)
          assignment.insert(def.first, evaluate(def.second, assignment, ns));
        return assignment;
      };

      // differential: the normal form agrees with the expression under the
      // definitions
      std::map<polynomial_normal_formt::term_idt, std::vector<exprt>> groups;
      for(std::size_t i = 0; i < 300; ++i)
      {
        const exprt e = gen.gen(type, i < 20 ? 4 : 2);
        const auto id = nf.normalize(e);
        auto &group = groups[id];
        if(std::find(group.begin(), group.end(), e) == group.end())
          group.push_back(e);
        if(i >= 20)
          continue;
        const exprt normal = nf.to_expr(id);
        for(std::size_t j = 0; j < 50; ++j)
        {
          const replace_symbolt assignment = full_assignment();
          const exprt v1 = evaluate(e, assignment, ns);
          const exprt v2 = evaluate(normal, assignment, ns);
          if(v1 != v2)
          {
            INFO("expr: " << e.pretty());
            INFO("normal form: " << normal.pretty());
            REQUIRE(v1 == v2);
          }
        }
      }

      // key soundness: equal keys agree under the definitions
      for(const auto &group : groups)
      {
        if(group.second.size() < 2)
          continue;
        ++nontrivial_groups;
        for(std::size_t j = 0; j < 5; ++j)
        {
          const replace_symbolt assignment = full_assignment();
          const exprt v0 = evaluate(group.second.front(), assignment, ns);
          for(const exprt &other : group.second)
          {
            const exprt v = evaluate(other, assignment, ns);
            if(v != v0)
            {
              INFO("a: " << group.second.front().pretty());
              INFO("b: " << other.pretty());
              REQUIRE(v == v0);
            }
          }
        }
      }
      definitions_used += nf.number_of_definitions_used();
    }
  }
  REQUIRE(definitions_used > 20);
  REQUIRE(nontrivial_groups > 50);
}

TEST_CASE(
  "polynomial normal form: definitions are seen through",
  "[core][solvers][flattening][polynorm]")
{
  polynomial_normal_formt nf;
  const unsignedbv_typet u16(16);
  const symbol_exprt a("a", u16), b("b", u16), s("s", u16), l("l", u16);
  nf.record_definition(s, plus_exprt(a, b));
  nf.record_definition(l, mult_exprt(s, s));
  const exprt r = multi_ary_exprt(
    ID_plus,
    {mult_exprt(a, a),
     mult_exprt(from_integer(2, u16), mult_exprt(a, b)),
     mult_exprt(b, b)},
    u16);
  REQUIRE(nf.normalize(l) == nf.normalize(r));
  REQUIRE(nf.number_of_definitions_used() == 2);
  // the mutant differs
  REQUIRE(nf.normalize(plus_exprt(l, from_integer(1, u16))) != nf.normalize(r));
  // a symbol normalized before its definition keeps its atom key (sound)
  const symbol_exprt t("t", u16);
  const auto before = nf.normalize(t);
  nf.record_definition(t, plus_exprt(a, b));
  REQUIRE(nf.normalize(t) == before);
  REQUIRE(nf.normalize(t) != nf.normalize(plus_exprt(a, b)));
  // a (non-SSA) cycle terminates and is an atom
  const symbol_exprt c1("c1", u16), c2("c2", u16);
  nf.record_definition(c1, plus_exprt(c2, a));
  nf.record_definition(c2, plus_exprt(c1, a));
  nf.normalize(c1);
  // definitions of a different type are ignored
  const symbol_exprt w("w", unsignedbv_typet(32));
  nf.record_definition(w, plus_exprt(a, b));
  REQUIRE(nf.term_type(nf.normalize(w)) == unsignedbv_typet(32));
}
