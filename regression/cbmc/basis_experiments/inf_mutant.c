#include <stdint.h>

// X4 (--dyadic-class-lemmas) soundness control: x - x is NaN for x = +-inf
// or NaN, so it is not +0 bitwise and this must FAIL.
int main()
{
  float x;
  float z = x - x;
  __CPROVER_assert(*(uint32_t *)&z == 0u, "x - x == +0 bitwise (mutant)");
  return 0;
}
