#include <stdint.h>

// X2 (--polynorm-shifts), CS3 fact F4: the Q31 rescale of a product with
// -0.5 equals the hand code's -(a >> 1) - (a & 1) (floor semantics).
int main()
{
  int32_t a;
  int32_t r1 = (int32_t)(((int64_t)a * -(1LL << 30)) >> 31);
  int32_t r2 = -(a >> 1) - (a & 1);
  __CPROVER_assert(r1 == r2, "Q31 a * -0.5 equals the hand code");
  return 0;
}
