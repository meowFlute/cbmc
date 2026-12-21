#include <assert.h>
#include <math.h>

int main(void)
{
  float x;
  __CPROVER_assume(x >= 1.0f && x <= 9.0f);
  float r = sqrtf(x);
  assert(r >= 1.0f && r <= 3.0f);
  float sq = r * r;
  assert(sq >= 0.99f && sq <= 9.01f);

  double a;
  __CPROVER_assume(a >= -1.0 && a <= 1.0);
  double at = atan(a);
  assert(at >= -0.79 && at <= 0.79);
  return 0;
}
