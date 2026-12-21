/*******************************************************************\

Module: Unit tests for the crosswise lazy congruence of --refine-dyadic

Author: CBMC Contributors

\*******************************************************************/

/// \file
/// Miters x*y vs y'*x' whose operand equalities x'=x, y'=y only hold through
/// separate literals, so that the structural approx_cache cannot share the
/// two products and only the crosswise lazy congruence lemma can relate them.

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/message.h>
#include <util/std_expr.h>

#include <solvers/refinement/bv_refinement.h>
#include <solvers/refinement/dyadic_interval.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

#include <random>
#include <regex>
#include <sstream>

namespace
{
struct miter_resultt
{
  decision_proceduret::resultt result;
  std::string log;
  mp_integer x, y, x2, y2;
};

std::size_t stat_value(const std::string &log, const std::string &name)
{
  const std::regex re(name + "=([0-9]+)");
  std::smatch m;
  REQUIRE(std::regex_search(log, m, re));
  return std::stoul(m[1].str());
}

/// x*y != y2*x2 with x2 == x and y2 == y + delta. The miter is added first
/// so that x2 and y2 get their own literals (an equality whose lhs is a
/// not-yet-converted symbol would otherwise alias the literals).
miter_resultt solve_miter(
  const typet &t,
  const mp_integer &delta,
  const mp_integer &x_lo,
  const mp_integer &x_hi,
  const mp_integer &y_lo,
  const mp_integer &y_hi,
  bool commutative)
{
  std::ostringstream out;
  stream_message_handlert message_handler(out);
  message_handler.set_verbosity(messaget::M_STATISTICS);

  satcheck_no_simplifiert sat(message_handler);
  bv_refinementt::infot info;
  info.ns = &empty_namespace;
  info.prop = &sat;
  info.message_handler = &message_handler;
  info.refine_arithmetic = true;
  info.refine_dyadic = true;
  info.dyadic_lazy_commutative = commutative;
  bv_refinementt solver(info);

  const symbol_exprt x("x", t), y("y", t), x2("x2", t), y2("y2", t);
  solver << notequal_exprt(mult_exprt(x, y), mult_exprt(y2, x2));
  solver << equal_exprt(x2, x);
  if(delta == 0)
    solver << equal_exprt(y2, y);
  else
    solver << equal_exprt(y2, plus_exprt(y, from_integer(delta, t)));
  solver << binary_relation_exprt(x, ID_ge, from_integer(x_lo, t));
  solver << binary_relation_exprt(x, ID_le, from_integer(x_hi, t));
  solver << binary_relation_exprt(y, ID_ge, from_integer(y_lo, t));
  solver << binary_relation_exprt(y, ID_le, from_integer(y_hi, t));

  miter_resultt r;
  r.result = solver();
  if(r.result == decision_proceduret::resultt::D_SATISFIABLE)
  {
    const auto get = [&](const exprt &e)
    { return numeric_cast_v<mp_integer>(to_constant_expr(solver.get(e))); };
    r.x = get(x);
    r.y = get(y);
    r.x2 = get(x2);
    r.y2 = get(y2);
  }
  r.log = out.str();
  return r;
}
} // namespace

TEST_CASE(
  "dyadic_lazy_comm: commuted products on separate literals (random)",
  "[core][solvers][refinement][dyadic_lazy_comm]")
{
  std::mt19937_64 rng(0xc0331u);

  for(int iter = 0; iter < 32; ++iter)
  {
    const std::size_t w = (rng() & 1) ? 16 : 8;
    const bool is_signed = (rng() & 1) != 0;
    const typet t =
      is_signed ? typet(signedbv_typet(w)) : typet(unsignedbv_typet(w));
    const mp_integer min =
      is_signed ? -power(mp_integer(2), w - 1) : mp_integer(0);
    const mp_integer span = power(mp_integer(2), w);
    const auto rand_range = [&](mp_integer &lo, mp_integer &hi)
    {
      // a random interval with at least two elements (so it contains an odd
      // value and the mutants below stay satisfiable)
      lo = min + mp_integer((unsigned long)(rng() % (span - 2).to_ulong()));
      hi =
        lo + 1 +
        mp_integer((unsigned long)(rng() % (min + span - lo - 1).to_ulong()));
    };
    mp_integer x_lo, x_hi, y_lo, y_hi;
    rand_range(x_lo, x_hi);
    rand_range(y_lo, y_hi);
    // the mutant shift y2 = y + delta with delta odd (x*delta == 0 mod 2^w
    // iff x == 0 mod 2^w, which the interval cannot force)
    const mp_integer delta = mp_integer((unsigned long)(2 * (rng() % 7) + 1));

    INFO(
      "w=" << w << " signed=" << is_signed << " x in [" << x_lo << "," << x_hi
           << "] y in [" << y_lo << "," << y_hi << "] delta=" << delta);

    {
      const miter_resultt r = solve_miter(t, 0, x_lo, x_hi, y_lo, y_hi, true);
      INFO(r.log);
      REQUIRE(r.result == decision_proceduret::resultt::D_UNSATISFIABLE);
      // the products were not shared structurally: the crosswise lemma did it
      REQUIRE(stat_value(r.log, "congruence_hits") == 0);
      REQUIRE(stat_value(r.log, "lazy_commutative_lemmas") > 0);
    }
    {
      const miter_resultt r =
        solve_miter(t, delta, x_lo, x_hi, y_lo, y_hi, true);
      INFO(r.log);
      REQUIRE(r.result == decision_proceduret::resultt::D_SATISFIABLE);
      // the model must be a real counterexample on the host
      REQUIRE(r.x2 == r.x);
      REQUIRE(pack_int_value(r.y2 - r.y - delta, w) == 0);
      REQUIRE(r.x >= x_lo);
      REQUIRE(r.x <= x_hi);
      REQUIRE(r.y >= y_lo);
      REQUIRE(r.y <= y_hi);
      REQUIRE(pack_int_value(r.x * r.y, w) != pack_int_value(r.y2 * r.x2, w));
    }
  }
}

TEST_CASE(
  "dyadic_lazy_comm: flag off keeps the statistics line unchanged",
  "[core][solvers][refinement][dyadic_lazy_comm]")
{
  const unsignedbv_typet t(8);
  const miter_resultt r = solve_miter(t, 0, 0, 255, 0, 255, false);
  REQUIRE(r.result == decision_proceduret::resultt::D_UNSATISFIABLE);
  REQUIRE(r.log.find("lazy_commutative_lemmas") == std::string::npos);
}
