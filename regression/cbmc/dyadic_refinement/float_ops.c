#include <assert.h>

int main(void)
{
  float x, y;
  __CPROVER_assume(x >= 1.0f && x <= 4.0f);
  __CPROVER_assume(y >= 0.5f && y <= 2.0f);
  float s = x + y;
  float d = x - y;
  float p = x * y;
  float q = x / y;
  assert(s >= 1.5f && s <= 6.0f);
  assert(d >= -1.0f && d <= 3.5f);
  assert(p >= 0.5f && p <= 8.0f);
  assert(q >= 0.5f && q <= 8.0f);

  double dx, dy;
  __CPROVER_assume(dx >= -4.0 && dx <= -1.0);
  __CPROVER_assume(dy >= 2.0 && dy <= 8.0);
  double dp = dx * dy;
  double dq = dx / dy;
  assert(dp >= -32.0 && dp <= -2.0);
  assert(dq >= -2.0 && dq <= -0.125);
  return 0;
}
