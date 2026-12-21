#include <assert.h>
#include <stdint.h>

int main(void)
{
  int16_t a;
  int16_t b;
  __CPROVER_assume(a >= 0 && a <= 100);
  __CPROVER_assume(b >= 0 && b <= 100);
  int32_t prod = (int32_t)a * (int32_t)b;
  assert(prod >= 0 && prod <= 10000);
  return 0;
}
