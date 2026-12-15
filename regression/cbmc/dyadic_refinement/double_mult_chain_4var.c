#include <assert.h>

int main(void)
{
  double a, b, c, d;
  __CPROVER_assume(a >= 1.0 && a <= 2.0);
  __CPROVER_assume(b >= 1.0 && b <= 2.0);
  __CPROVER_assume(c >= 1.0 && c <= 2.0);
  __CPROVER_assume(d >= 1.0 && d <= 2.0);
  double r = ((a * b) * (c * d)) / ((a + b) + (c + d));
  assert(r >= 0.12 && r <= 4.05);
  return 0;
}
