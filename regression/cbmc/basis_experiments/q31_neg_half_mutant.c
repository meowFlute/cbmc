#include <stdint.h>

// X2 (--polynorm-shifts) soundness control: without the (a & 1) correction
// the hand code rounds the wrong way for odd a, so this must FAIL.
int main()
{
  int32_t a;
  int32_t r1 = (int32_t)(((int64_t)a * -(1LL << 30)) >> 31);
  int32_t r2 = -(a >> 1);
  __CPROVER_assert(r1 == r2, "Q31 a * -0.5 equals -(a >> 1) (mutant)");
  return 0;
}
