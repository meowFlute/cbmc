#include <stdint.h>

// Non-vacuity control for lazy_comm_float.c: b2 may be the next float after
// b, so the commuted products can differ and this must FAIL.
int main()
{
  uint32_t ua, ub, ua2, ub2;
  __CPROVER_assume(ua2 == ua);
  __CPROVER_assume(ub2 == ub || ub2 == ub + 1);
  float a = *(float *)&ua, b = *(float *)&ub;
  float a2 = *(float *)&ua2, b2 = *(float *)&ub2;
  float p = a * b;
  float q = b2 * a2;
  __CPROVER_assert(
    *(uint32_t *)&p == *(uint32_t *)&q,
    "float product commutes bitwise (mutant)");
  return 0;
}
