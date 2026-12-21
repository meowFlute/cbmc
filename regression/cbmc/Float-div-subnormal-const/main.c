// Test constant folding of a division with a subnormal dividend.
//
// Bug: ieee_floatt::operator/= did not normalize a subnormal dividend and
// discarded the remainder of the integer division. The quotient then reached
// align() with too few significant bits and was rounded incorrectly. All
// operands below are constants, so the division is evaluated by the
// constant folder rather than by a bit-level circuit.

#include <assert.h>
#include <float.h>

int main()
{
  // 0x1p-149f / 0x1.8p-126f is 0x1.5555...p-24, which rounds to nearest even
  // as 0x1.555556p-24f (the buggy folder produced 0x1.555554p-24f).
  const float r = 0x1p-149f / 0x1.8p-126f;
  assert(r == 0x1.555556p-24f);

  // 1/3 from two subnormals.
  const float a = 0x1p-149f;
  const float b = 0x3p-149f;
  const float r1 = a / b;
  assert(r1 == 0x1.555556p-2f);

  // 7/4 = 1.75 is exact.
  const float c = 0x7p-149f;
  const float d = 0x4p-149f;
  const float r2 = c / d;
  assert(r2 == 0x1.cp+0f);

  // Exact subnormal / normal case.
  const float e = FLT_MIN * 0.5f;
  const float f = 2.0f;
  const float r3 = e / f;
  assert(r3 == FLT_MIN * 0.25f);

  // Negative operands.
  const float g = -0x1p-149f;
  const float h = 0x1.8p-126f;
  const float r4 = g / h;
  assert(r4 == -0x1.555556p-24f);

  // Formats whose spec.f is a power of two.
  typedef __CPROVER_floatbv[7][2] fp_f2_t;
  const fp_f2_t k = (fp_f2_t)0x1p-8f;
  const fp_f2_t l = (fp_f2_t)0x1.8p-6f;
  const fp_f2_t r5 = k / l;
  assert(r5 == (fp_f2_t)0x1.4p-3f);

  typedef __CPROVER_floatbv[14][8] fp_f8_t;
  const fp_f8_t m = (fp_f8_t)0x1p-22f;
  const fp_f8_t n = (fp_f8_t)0x1.c6p-14f;
  const fp_f8_t r6 = m / n;
  assert(r6 == (fp_f8_t)0x1.21p-9f);

  // double: 1/3 from two subnormals.
  const double o = 0x1p-1074;
  const double p = 0x3p-1074;
  const double r7 = o / p;
  assert(r7 == 0x1.5555555555555p-2);

  return 0;
}
