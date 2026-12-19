#include <stdint.h>

// Z_{2^32} -> Z_{2^16} is a ring homomorphism. The plain form
// (uint16_t)(a * b) == (uint16_t)((uint16_t)a * (uint16_t)b) is already
// closed by the simplifier (it pushes the truncation into the product;
// checked with --show-vcc), so the truncation is combined with
// distributivity here: the simplifier pushes the casts down to the symbols
// and the 16-bit distributivity is left for the normal form, which must
// read (uint16_t)a, a truncation of a 32-bit atom, as a mod 2^16.
int main()
{
  uint32_t a, b, c;
  uint16_t l = (uint16_t)(a * (b + c));
  uint16_t r =
    (uint16_t)((uint16_t)a * (uint16_t)b + (uint16_t)a * (uint16_t)c);
  __CPROVER_assert(l == r, "truncation is a ring homomorphism");
  return 0;
}
