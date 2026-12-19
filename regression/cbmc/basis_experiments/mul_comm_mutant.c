#include <stdint.h>

// Non-vacuity control for mul_comm_64.c: must FAIL.
int main()
{
  int32_t a, b;
  int64_t p = (int64_t)a * (int64_t)b;
  int64_t q = (int64_t)b * (int64_t)a + (a == 7);
  __CPROVER_assert(p == q, "multiplication commutes (mutant)");
  return 0;
}
