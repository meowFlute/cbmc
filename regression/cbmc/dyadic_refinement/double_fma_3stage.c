#include <assert.h>
#include <math.h>

int main(void)
{
  double x0, x1, x2, state;
  __CPROVER_assume(x0 >= -1.0 && x0 <= 1.0);
  __CPROVER_assume(x1 >= -1.0 && x1 <= 1.0);
  __CPROVER_assume(x2 >= -1.0 && x2 <= 1.0);
  __CPROVER_assume(state >= -2.0 && state <= 2.0);

  double s1 = fma(0.5, state, 0.25 * x0);
  double s2 = fma(0.5, s1, 0.25 * x1);
  double s3 = fma(0.5, s2, 0.25 * x2);
  assert(s3 >= -1.0 && s3 <= 1.0);
  return 0;
}
