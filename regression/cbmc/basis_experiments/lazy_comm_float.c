#include <stdint.h>

// X1b: bitwise a*b == b2*a2 for float (round to nearest even), with the
// operands of the second product separate nondet copies assumed bitwise
// equal to those of the first (bitwise, so that NaN payloads and signed
// zeros are equal too). Only the crosswise lazy congruence lemma of
// --dyadic-lazy-commutative relates the two products. (Bits are moved
// through pointer casts, not unions: field-sensitive symex treats the members
// of an uninitialised union as independent.)
int main()
{
  uint32_t ua, ub, ua2, ub2;
  __CPROVER_assume(ua2 == ua);
  __CPROVER_assume(ub2 == ub);
  float a = *(float *)&ua, b = *(float *)&ub;
  float a2 = *(float *)&ua2, b2 = *(float *)&ub2;
  float p = a * b;
  float q = b2 * a2;
  __CPROVER_assert(
    *(uint32_t *)&p == *(uint32_t *)&q, "float product commutes bitwise");
  return 0;
}
