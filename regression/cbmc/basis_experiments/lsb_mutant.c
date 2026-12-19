#include <stdint.h>

// Non-vacuity control for lsb_identity.c: bit 8 of a*b is not determined by
// the low bytes of the operands, so this must FAIL.
int main()
{
  uint32_t a, b;
  uint32_t l = (a * b) & 0x1FF;
  uint32_t r = ((a & 0xFF) * (b & 0xFF)) & 0xFF;
  __CPROVER_assert(l == r, "low byte of a product (mutant)");
  return 0;
}
