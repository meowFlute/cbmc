#include <assert.h>

int main(void)
{
  double x;
  __CPROVER_assume(x >= 0.0 && x <= 2.0);
  double p = ((x - 3.0) * x + 2.0) * x + 5.0;
  // Minimum on [0, 2] occurs around x = 1 + 1/sqrt(3) ~ 1.57735, p ~ 4.6151.
  assert(p >= 4.7);
  return 0;
}
