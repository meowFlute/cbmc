#include <assert.h>
#include <stdint.h>

int main(void)
{
  uint64_t a, b;
  __CPROVER_assume(a >= 1000000ULL && a <= 2000000ULL);
  __CPROVER_assume(b >= 100ULL && b <= 200ULL);
  uint64_t q = a / b;
  // Max is 2000000 / 100 = 20000, so q <= 19000 fails.
  assert(q <= 19000ULL);
  return 0;
}
