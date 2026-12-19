#include <assert.h>

struct S
{
  float f;
  int i;
};

struct S a[2];

int main()
{
  float x;
  int n;
  __CPROVER_assume(x == 2.0f);

  // a struct with a float member is a flat bit-vector in the SMT-LIB output
  struct S s = {.f = x, .i = n};
  struct S t = s;
  t.f = s.f + 1.0f;
  assert(s.f == 2.0f);
  assert(t.f == 3.0f);
  assert(t.i == n);

  struct S *p = n ? &t : &s;
  assert(p->f >= 2.0f);
  return 0;
}
