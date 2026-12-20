#include <stdint.h>

// X2 (--polynorm-shifts): floor semantics of shifts with a negative and a
// positive remainder, for ashr and lshr.
int main()
{
  int16_t h;
  uint16_t u;
  int32_t x = ((int32_t)h * 2 - 1) >> 1;
  __CPROVER_assert(x == h - 1, "(2h - 1) >> 1 == h - 1");
  int32_t y = ((int32_t)h + 1) >> 1;
  __CPROVER_assert(y == (h >> 1) + (h & 1), "(h + 1) >> 1 rounds up");
  uint32_t z = ((uint32_t)u * 6u + 1u) >> 1;
  __CPROVER_assert(z == (uint32_t)u * 3u, "(6u + 1) >> 1 == 3u");
  return 0;
}
