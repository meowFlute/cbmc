#include <assert.h>

int main()
{
  unsigned a, b;
  // x and y are copies of a and b: the same literals in the formula
  unsigned x = a, y = b;

  assert(a + b == x + y);
  assert(a - b == x - y);
  assert(a * b == x * y);
  assert(-a == -x);
  assert(a << (b & 7) == x << (y & 7));
  assert(a >> (b & 7) == x >> (y & 7));
  assert(a / 7 == x / 7);
  assert(a % 7 == x % 7);

  return 0;
}
