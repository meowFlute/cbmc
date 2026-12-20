#include <stdint.h>

// X2 (--polynorm-shifts) soundness control: 2a may wrap in 32 bits, so
// (2a) >> 1 is not a and this must FAIL (the range check must reject it).
int main()
{
  int32_t a;
  int32_t x = (int32_t)((uint32_t)a * 2u) >> 1;
  __CPROVER_assert(x == a, "(2a) >> 1 == a (mutant)");
  return 0;
}
