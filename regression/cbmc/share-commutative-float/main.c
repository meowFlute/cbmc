#include <assert.h>

union fu
{
  float f;
  unsigned u;
};

int main()
{
  float a, b;
  // x and y are the operands a and b in the other order
  float x = b, y = a;
  union fu p, q;

  p.f = a + b;
  q.f = x + y;
  assert(p.u == q.u);

  p.f = a * b;
  q.f = x * y;
  assert(p.u == q.u);

  return 0;
}
