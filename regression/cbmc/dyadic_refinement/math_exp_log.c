#include <assert.h>
#include <math.h>

int main(void)
{
  float x;
  __CPROVER_assume(x >= 0.0f && x <= 1.0f);
  float e = expf(x);
  assert(e >= 1.0f && e <= 2.72f);

  float y;
  __CPROVER_assume(y >= 1.0f && y <= 4.0f);
  float l = logf(y);
  assert(l >= 0.0f && l <= 1.39f);

  double dx;
  __CPROVER_assume(dx >= 0.0 && dx <= 1.0);
  double de = exp(dx);
  assert(de >= 1.0 && de <= 2.72);
  return 0;
}
