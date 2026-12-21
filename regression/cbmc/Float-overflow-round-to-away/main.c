#include <assert.h>
#include <math.h>

float nondet_float(void);

int main(void)
{
  float x = nondet_float(), y = nondet_float();
  __CPROVER_assume(x == 3e38f && y == 3e38f);

  // ROUND_TO_AWAY (roundTiesToAway) is a round-to-nearest mode:
  // IEEE 754-2008 7.4 says overflow then delivers infinity with the sign of
  // the intermediate result, as under round-to-nearest-even.
  __CPROVER_rounding_mode = 4;
  assert(isinf(x + y) && x + y > 0);
  assert(isinf(x * y) && x * y > 0);
  assert(isinf(-x - y) && -x - y < 0);

  // Directed modes are unchanged: round toward zero gives the largest finite.
  __CPROVER_rounding_mode = 3;
  assert(x + y == 0x1.fffffep+127f);
  return 0;
}
