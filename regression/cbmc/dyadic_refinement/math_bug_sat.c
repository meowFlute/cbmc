#include <assert.h>
#include <math.h>

int main(void)
{
  float x;
  __CPROVER_assume(x >= 0.0f && x <= 2.0f);
  float s = sinf(x);
  // False: sinf(pi/2) == 1.0f > 0.95f -> MUST fail (SAT).
  assert(s <= 0.95f);
  return 0;
}
