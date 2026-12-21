#include <assert.h>

int main()
{
  unsigned a, c;
  unsigned x = a, y = c;

  // CBMC leaves the result of a division by zero unconstrained, so for c == 0
  // the two quotients (and the two remainders) may differ.
  unsigned q1 = a / c, q2 = x / y;
  assert(q1 == q2 || c != 0);

  unsigned r1 = a % c, r2 = x % y;
  assert(r1 == r2 || c != 0);

  return 0;
}
