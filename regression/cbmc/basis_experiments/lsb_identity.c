#include <stdint.h>

// 2-adic causality (--dyadic-lsb-cells): the low 8 bits of a product depend
// only on the low 8 bits of the operands.
int main()
{
  uint32_t a, b;
  uint32_t l = (a * b) & 0xFF;
  uint32_t r = ((a & 0xFF) * (b & 0xFF)) & 0xFF;
  __CPROVER_assert(l == r, "low byte of a product");
  return 0;
}
