#include <stdint.h>

// X2 (--polynorm-shifts) soundness control: (2h - 1) >> 1 rounds down to
// h - 1, not up to h, so this must FAIL.
int main()
{
  int16_t h;
  int32_t x = ((int32_t)h * 2 - 1) >> 1;
  __CPROVER_assert(x == h, "(2h - 1) >> 1 == h (mutant)");
  return 0;
}
