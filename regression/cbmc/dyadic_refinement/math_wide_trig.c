#include <assert.h>
#include <math.h>

int main(void)
{
  double x;
  __CPROVER_assume(x >= 1000.0 && x <= 1000.1);
  double s = sin(x);
  // sin(1000.0) ~ 0.82688, sin(1000.1) ~ 0.87809
  assert(s >= 0.8 && s <= 0.9);
  return 0;
}
