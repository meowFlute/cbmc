#include <stdint.h>

// X1b: commuted widened products whose operands are equal only through
// assumptions on separate nondet copies (a2 == a, b2 == b), so the operand
// literals differ and the structural approx_cache cannot share the two
// products. Only the crosswise lazy congruence lemma of
// --dyadic-lazy-commutative relates (a*b) with (b2*a2).
int main()
{
  int32_t a, b, a2, b2;
  __CPROVER_assume(a2 == a);
  __CPROVER_assume(b2 == b);
  int64_t p = (int64_t)a * (int64_t)b;
  int64_t q = (int64_t)b2 * (int64_t)a2;
  __CPROVER_assert(p == q, "commuted product over equal copies");
  return 0;
}
