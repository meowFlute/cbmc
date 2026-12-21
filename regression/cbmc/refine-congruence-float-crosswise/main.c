// As refine-congruence-int-crosswise, for float multiplication and addition
// with the default (constant) rounding mode. NaN results are canonical, so
// the results agree bit for bit.

union fu
{
  float f;
  unsigned u;
};

int main()
{
  float a, b;
  _Bool c;
  union fu p, q, r, s;

  p.f = a * b;
  q.f = (c ? a : b) * (c ? b : a);
  __CPROVER_assert(p.u == q.u, "product does not depend on the operand order");

  r.f = a + b;
  s.f = (c ? a : b) + (c ? b : a);
  __CPROVER_assert(r.u == s.u, "sum does not depend on the operand order");

  return 0;
}
