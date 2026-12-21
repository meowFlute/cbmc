#include <assert.h>

union fu
{
  float f;
  unsigned u;
};

int nondet_int(void);

int main()
{
  float a, b;
  float x = a, y = b;
  union fu p, q;

  // A rounding mode that is not a constant: for a value outside 0..4 the
  // float circuits return unconstrained bits, so the two sums may differ.
  __CPROVER_rounding_mode = nondet_int();
  p.f = a + b;
  q.f = x + y;
  assert(p.u == q.u);

  // Two different constant rounding modes (0: to nearest, 3: toward zero).
  __CPROVER_rounding_mode = 0;
  p.f = a * b;
  __CPROVER_rounding_mode = 3;
  q.f = x * y;
  assert(p.u == q.u);

  return 0;
}
