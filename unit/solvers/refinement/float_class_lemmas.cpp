/*******************************************************************\

Module: Unit tests for the IEEE class lemmas of --dyadic-class-lemmas

Author: CBMC Contributors

\*******************************************************************/

/// \file
/// Soundness of src/solvers/refinement/float_class_lemmas.cpp:
///  1. every lemma is implied by the exact float_utilst circuit, for all
///     binary16 and binary32 operands and all 2^32 rounding-mode values
///     (SAT; UNSAT expected for the negated lemma);
///  2. on the binary16 class representatives, under all five rounding modes,
///     the lemmas admit the result computed by ieee_floatt (SAT expected);
///  3. the lemmas are not vacuous: they force NaN for inf - inf, the sign of
///     (+0) + (-0) under round-down, and x + 0 == x.

#include <util/arith_tools.h>
#include <util/cout_message.h>
#include <util/ieee_float.h>
#include <util/irep_ids.h>
#include <util/message.h>

#include <solvers/floatbv/float_utils.h>
#include <solvers/refinement/float_class_lemmas.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/use_catch.h>

#include <string>
#include <vector>

namespace
{
const std::vector<irep_idt> &float_ops()
{
  static const std::vector<irep_idt> ops = {
    ID_floatbv_plus, ID_floatbv_minus, ID_floatbv_mult, ID_floatbv_div};
  return ops;
}

bvt compute(float_utilst &fu, const irep_idt &op, const bvt &a, const bvt &b)
{
  if(op == ID_floatbv_plus)
    return fu.add(a, b);
  if(op == ID_floatbv_minus)
    return fu.sub(a, b);
  if(op == ID_floatbv_mult)
    return fu.mul(a, b);
  return fu.div(a, b);
}

void push_bits(bvt &assumptions, const bvt &vars, mp_integer raw)
{
  for(const literalt &l : vars)
  {
    assumptions.push_back((raw % 2) == 1 ? l : !l);
    raw /= 2;
  }
}

/// binary16 class representatives, positive and negative: 0, least and
/// greatest subnormal, least normal, 1, greatest normal, infinity; plus
/// two NaNs.
std::vector<unsigned> half_representatives()
{
  std::vector<unsigned> reps;
  for(unsigned mag :
      {0x0000u, 0x0001u, 0x03ffu, 0x0400u, 0x3c00u, 0x7bffu, 0x7c00u})
  {
    reps.push_back(mag);
    reps.push_back(mag | 0x8000u);
  }
  reps.push_back(0x7e00u);
  reps.push_back(0xfc01u);
  return reps;
}
} // namespace

TEST_CASE(
  "float_class_lemmas: every lemma is implied by the exact binary16 and "
  "binary32 circuits",
  "[core][solvers][refinement][float_class_lemmas]")
{
  null_message_handlert mh;

  for(const ieee_float_spect &spec :
      {ieee_float_spect::half_precision(),
       ieee_float_spect::single_precision()})
    for(const irep_idt &op : float_ops())
    {
      satcheck_no_simplifiert solver(mh);
      const bvt a = solver.new_variables(spec.width());
      const bvt b = solver.new_variables(spec.width());
      // fully symbolic rounding mode, including values outside 0..4
      const bvt rm = solver.new_variables(32);

      float_utilst fu(solver);
      fu.spec = spec;
      fu.set_rounding_mode(rm);
      const bvt r = compute(fu, op, a, b);

      const std::vector<literalt> lemmas =
        float_class_lemmas(solver, spec, op, a, b, rm, r);
      REQUIRE(lemmas.size() >= 6);

      for(std::size_t i = 0; i < lemmas.size(); ++i)
      {
        INFO("width " << spec.width() << ", op " << op << ", lemma #" << i);
        const auto res = solver.prop_solve({!lemmas[i]});
        if(res != propt::resultt::P_UNSATISFIABLE)
        {
          const auto val = [&](const bvt &v)
          {
            mp_integer x = 0;
            for(std::size_t k = v.size(); k-- > 0;)
              x = x * 2 + (solver.l_get(v[k]).is_true() ? 1 : 0);
            return integer2string(x, 16);
          };
          INFO(
            "a 0x" << val(a) << ", b 0x" << val(b) << ", rm 0x" << val(rm)
                   << ", r 0x" << val(r));
          REQUIRE(res == propt::resultt::P_UNSATISFIABLE);
        }
      }
    }
}

TEST_CASE(
  "float_class_lemmas: lemmas admit the ieee_floatt result on binary16 class "
  "representatives under every rounding mode",
  "[core][solvers][refinement][float_class_lemmas]")
{
  const ieee_float_spect spec = ieee_float_spect::half_precision();
  null_message_handlert mh;
  const std::vector<unsigned> reps = half_representatives();

  for(const irep_idt &op : float_ops())
  {
    satcheck_no_simplifiert solver(mh);
    const bvt a = solver.new_variables(spec.width());
    const bvt b = solver.new_variables(spec.width());
    const bvt rm = solver.new_variables(32);
    const bvt r = solver.new_variables(spec.width());
    for(const literalt &l : float_class_lemmas(solver, spec, op, a, b, rm, r))
    {
      solver.l_set_to_true(l);
    }

    // the same, with the rounding mode left implicit (round to even)
    satcheck_no_simplifiert solver_rne(mh);
    const bvt a2 = solver_rne.new_variables(spec.width());
    const bvt b2 = solver_rne.new_variables(spec.width());
    const bvt r2 = solver_rne.new_variables(spec.width());
    for(const literalt &l :
        float_class_lemmas(solver_rne, spec, op, a2, b2, bvt{}, r2))
    {
      solver_rne.l_set_to_true(l);
    }

    for(unsigned x : reps)
      for(unsigned y : reps)
        for(int mode = 0; mode <= 4; ++mode)
        {
          const auto rounding = static_cast<ieee_floatt::rounding_modet>(mode);
          ieee_floatt fx(spec, rounding), fy(spec, rounding);
          fx.unpack(x);
          fy.unpack(y);
          if(op == ID_floatbv_plus)
            fx += fy;
          else if(op == ID_floatbv_minus)
            fx -= fy;
          else if(op == ID_floatbv_mult)
            fx *= fy;
          else
            fx /= fy;
          const mp_integer exact = fx.pack();

          INFO(
            "op " << op << ", x 0x" << std::hex << x << ", y 0x" << y
                  << ", result 0x" << integer2string(exact, 16) << std::dec
                  << ", rm " << mode);
          bvt assumptions;
          push_bits(assumptions, a, x);
          push_bits(assumptions, b, y);
          push_bits(assumptions, rm, mode);
          push_bits(assumptions, r, exact);
          REQUIRE(
            solver.prop_solve(assumptions) == propt::resultt::P_SATISFIABLE);

          if(mode == 0)
          {
            bvt assumptions2;
            push_bits(assumptions2, a2, x);
            push_bits(assumptions2, b2, y);
            push_bits(assumptions2, r2, exact);
            REQUIRE(
              solver_rne.prop_solve(assumptions2) ==
              propt::resultt::P_SATISFIABLE);
          }
        }
  }
}

TEST_CASE(
  "float_class_lemmas: lemmas pin the special cases",
  "[core][solvers][refinement][float_class_lemmas]")
{
  const ieee_float_spect spec = ieee_float_spect::half_precision();
  null_message_handlert mh;

  // returns true iff result bits r_raw are admitted for a op b under rm
  const auto admitted =
    [&](const irep_idt &op, unsigned x, unsigned y, int mode, unsigned r_raw)
  {
    satcheck_no_simplifiert solver(mh);
    const bvt a = solver.new_variables(spec.width());
    const bvt b = solver.new_variables(spec.width());
    const bvt rm = solver.new_variables(32);
    const bvt r = solver.new_variables(spec.width());
    for(const literalt &l : float_class_lemmas(solver, spec, op, a, b, rm, r))
      solver.l_set_to_true(l);
    bvt assumptions;
    push_bits(assumptions, a, x);
    push_bits(assumptions, b, y);
    push_bits(assumptions, rm, mode);
    push_bits(assumptions, r, r_raw);
    return solver.prop_solve(assumptions) == propt::resultt::P_SATISFIABLE;
  };

  // inf - inf is NaN, not 0
  REQUIRE_FALSE(admitted(ID_floatbv_minus, 0x7c00, 0x7c00, 0, 0x0000));
  REQUIRE(admitted(ID_floatbv_minus, 0x7c00, 0x7c00, 0, 0x7e00));
  // (+0) + (-0) is +0 except under round-down
  REQUIRE_FALSE(admitted(ID_floatbv_plus, 0x0000, 0x8000, 0, 0x8000));
  REQUIRE_FALSE(admitted(ID_floatbv_plus, 0x0000, 0x8000, 1, 0x0000));
  REQUIRE(admitted(ID_floatbv_plus, 0x0000, 0x8000, 1, 0x8000));
  // 1 + 0 == 1 bitwise; (-0) + 0 is not -0 under RNE
  REQUIRE_FALSE(admitted(ID_floatbv_plus, 0x3c00, 0x0000, 0, 0x3c01));
  REQUIRE_FALSE(admitted(ID_floatbv_plus, 0x8000, 0x0000, 0, 0x8000));
  // x - x is +0 under RNE for finite x
  REQUIRE_FALSE(admitted(ID_floatbv_minus, 0x3c01, 0x3c01, 0, 0x8000));
  // 0 * inf is NaN, inf * -1 is -inf
  REQUIRE_FALSE(admitted(ID_floatbv_mult, 0x0000, 0x7c00, 0, 0x0000));
  REQUIRE_FALSE(admitted(ID_floatbv_mult, 0x7c00, 0xbc00, 0, 0x7c00));
  REQUIRE(admitted(ID_floatbv_mult, 0x7c00, 0xbc00, 0, 0xfc00));
  // 1 / 0 is +inf; 0 / 0 is NaN
  REQUIRE_FALSE(admitted(ID_floatbv_div, 0x3c00, 0x0000, 0, 0x7bff));
  REQUIRE_FALSE(admitted(ID_floatbv_div, 0x0000, 0x0000, 0, 0x0000));
  // max * 2 under round-to-zero is not inf
  REQUIRE_FALSE(admitted(ID_floatbv_mult, 0x7bff, 0x4000, 3, 0x7c00));
}
