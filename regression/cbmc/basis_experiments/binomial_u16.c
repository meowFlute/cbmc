#include <stdint.h>

// (a+b)^2 == a^2 + 2ab + b^2 mod 2^16. The arithmetic happens in int after
// the usual promotions; the results are truncated to 16 bits. Written as
// single expressions on purpose: an intermediate variable (s = a + b;
// s * s) would be an SSA symbol, i.e. an atom for --polynorm, which does
// not see through assignments.
int main()
{
  uint16_t a, b;
  uint16_t l = (uint16_t)((uint16_t)(a + b) * (uint16_t)(a + b));
  uint16_t r = (uint16_t)(a * a + 2 * a * b + b * b);
  __CPROVER_assert(l == r, "(a+b)^2 == a^2 + 2ab + b^2 mod 2^16");
  return 0;
}
