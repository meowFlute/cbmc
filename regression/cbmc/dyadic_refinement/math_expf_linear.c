#include <assert.h>
#include <math.h>

int main(void)
{
  float x;
  __CPROVER_assume(x >= 0.0f && x <= 1.0f);
  float e = expf(x);
  assert(e >= 1.0f + x - 1e-4f);
  assert(e <= 2.72f);
  return 0;
}
