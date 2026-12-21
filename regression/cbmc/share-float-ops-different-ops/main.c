#include <assert.h>

union fu
{
  float f;
  unsigned u;
};

int main()
{
  unsigned a, b;
  unsigned x = a, y = b;
  // operands swapped in a non-commutative operation
  assert(a - b == y - x);
  // same operands, different operations
  assert(a * b == x + y);

  float c, d;
  float u = c, v = d;
  union fu p, q;
  // operands swapped in a non-commutative float operation
  p.f = c / d;
  q.f = v / u;
  assert(p.u == q.u);

  return 0;
}
