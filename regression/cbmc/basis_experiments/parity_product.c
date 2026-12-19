#include <stdint.h>

// 2-adic causality (--dyadic-lsb-cells): the parity of a product is the AND
// of the operands' parities.
int main()
{
  uint32_t a, b;
  __CPROVER_assert(((a * b) & 1) == ((a & 1) & (b & 1)), "parity of a product");
  return 0;
}
