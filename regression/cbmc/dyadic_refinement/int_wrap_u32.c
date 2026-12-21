#include <assert.h>
#include <stdint.h>

int main(void)
{
  uint32_t a, b;
  __CPROVER_assume(a >= 60000u && a <= 80000u);
  __CPROVER_assume(b >= 60000u && b <= 80000u);
  uint32_t prod = a * b;
  // 70000 * 70000 = 4900000000 wraps mod 2^32 to 605032704.
  assert(prod >= 1000000000u);
  return 0;
}
