#include <assert.h>

extern double nondet_double(void);

int main(void)
{
  double y;
  __CPROVER_assume(y >= -1.0 && y <= 1.0);

  for(int i = 0; i < 10; ++i)
  {
    double u = nondet_double();
    __CPROVER_assume(u >= -1.0 && u <= 1.0);
    y = 0.75 * y + 0.25 * u;
  }

  assert(y >= -1.05 && y <= 1.05);
  return 0;
}
