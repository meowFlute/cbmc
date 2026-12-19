#include <stdint.h>

// Non-vacuity control for lazy_comm_int.c: b2 may differ from b by one, so
// the commuted products can differ and this must FAIL.
int main()
{
  int32_t a, b, a2, b2;
  __CPROVER_assume(a2 == a);
  __CPROVER_assume(b2 == b || b2 == b + 1);
  int64_t p = (int64_t)a * (int64_t)b;
  int64_t q = (int64_t)b2 * (int64_t)a2;
  __CPROVER_assert(p == q, "commuted product over equal copies (mutant)");
  return 0;
}
