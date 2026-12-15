#include <assert.h>

int main(void)
{
  double x;
  __CPROVER_assume(x >= 0.0 && x <= 2.0);
  double p = ((x - 3.0) * x + 2.0) * x + 5.0;
  assert(p >= 4.0 && p <= 6.0);
  return 0;
}
