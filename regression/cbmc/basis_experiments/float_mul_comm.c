#include <stdint.h>

// Bitwise a*b == b*a for float, default rounding mode (round to nearest
// even, a constant after symex). The swapped operands reach the formula
// (checked with --show-vcc).
union bits
{
  float f;
  uint32_t u;
};

int main()
{
  float a, b;
  union bits u, v;
  u.f = a * b;
  v.f = b * a;
  __CPROVER_assert(u.u == v.u, "float multiplication commutes bitwise");
  return 0;
}
