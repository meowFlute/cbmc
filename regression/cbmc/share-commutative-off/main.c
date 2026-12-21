#include <assert.h>

union fu
{
  float f;
  unsigned u;
};

int main()
{
  float a, b;
  // x and y are copies of a and b: the same literals in the same order
  float x = a, y = b;
  union fu p, q;

  p.f = a + b;
  q.f = x + y;
  assert(p.u == q.u);

  return 0;
}
