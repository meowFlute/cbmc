#include <assert.h>
#include <stdint.h>

int main(void)
{
  int16_t a, b;
  __CPROVER_assume(a >= 100 && a <= 300);
  __CPROVER_assume(b >= 100 && b <= 300);
  int16_t wrapped = (int16_t)(a * b);
  // 200 * 200 = 40000 wraps to negative int16_t -> assertion MUST fail (SAT).
  assert(wrapped >= 0);
  return 0;
}
