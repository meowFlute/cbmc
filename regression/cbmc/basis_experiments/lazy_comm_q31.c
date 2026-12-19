#include <stdint.h>

// X1b, FOC-style: hand code q31_mul(s, d) vs model Mult(d2, s2), operands
// equal through separate copies (as when both sides read the same state
// through independently encoded muxes).
static int32_t q31_mul(int32_t x, int32_t y)
{
  return (int32_t)(((int64_t)x * y) >> 31);
}

int main()
{
  int32_t s, d, s2, d2;
  __CPROVER_assume(s2 == s);
  __CPROVER_assume(d2 == d);
  __CPROVER_assert(
    q31_mul(s, d) == q31_mul(d2, s2), "Q31 product commutes over copies");
  return 0;
}
