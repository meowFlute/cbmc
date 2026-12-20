#include <stdint.h>

// X4 (--dyadic-class-lemmas) soundness control: x + y*0.0f differs from x
// bitwise when x = -0 (sum is +0), y = +-inf (0*inf is NaN) or x is NaN, so
// this must FAIL.
int main()
{
  float x, y;
  float z = x + y * 0.0f;
  __CPROVER_assert(
    *(uint32_t *)&z == *(uint32_t *)&x, "x + y*0 == x bitwise (mutant)");
  return 0;
}
