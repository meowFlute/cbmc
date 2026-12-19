#include <stdint.h>

// Associativity. The simplifier flattens nested products into one n-ary
// product, so (a*b)*c and a*(b*c) both become a*b*c and the baseline already
// shares them (checked with --show-vcc). The operands are permuted as well so
// that the flattened products differ: a*b*c vs b*c*a.
int main()
{
  uint32_t a, b, c;
  uint32_t l = (a * b) * c;
  uint32_t r = b * (c * a);
  __CPROVER_assert(l == r, "associativity");
  return 0;
}
