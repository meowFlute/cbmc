#include <stdint.h>

// Must FAIL: (c & 1) is not in the ring and is not always zero.
int main()
{
  uint32_t a, b, c;
  uint32_t l = a * (b + c);
  uint32_t r = a * b + a * c + (c & 1);
  __CPROVER_assert(l == r, "distributivity (mutant)");
  return 0;
}
