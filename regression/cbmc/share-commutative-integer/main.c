#include <assert.h>

int main()
{
  unsigned a, b, c;
  // x, y and z hold the values of a, b and c in a different order
  unsigned x = b, y = c, z = a;

  assert(a + b == x + z);
  assert(a * b == x * z);
  assert(a + b + c == z + x + y);
  assert(a * b * c == y * z * x);

  return 0;
}
