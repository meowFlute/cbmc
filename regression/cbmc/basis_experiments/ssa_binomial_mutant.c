#include <stdint.h>

// (a+b)^2 == a^2 + 2ab + b^2 mod 2^16 MUTANT (must FAIL) through intermediate variables: s, l
// and r survive as SSA symbols (assigned in a separate, non-inlined-by-
// simplifier function and across a branch; checked with --show-vcc), so
// --polynorm only sees the identity by following the SSA definitions that
// boolbvt binds (boolbv_set_equality_to_true).
uint16_t sum(uint16_t x, uint16_t y)
{
  return x + y;
}

int main()
{
  uint16_t a, b;
  _Bool c;
  uint16_t s = sum(a, b);
  uint16_t l = s * s;
  uint16_t r;
  if(c)
    r = a * a + 2 * a * b + b * b;
  else
    r = b * b + 2 * b * a + a * a + (b == 3);
  __CPROVER_assert(l == r, "(a+b)^2 == a^2 + 2ab + b^2 mod 2^16");
  return 0;
}
