// The exact floating-point circuits return unconstrained bits for a rounding
// mode outside 0, ..., 4, so two multiplications of equal operands need not
// agree then, and the assertion fails for such a rounding mode.
// --refine-congruence must not force the two results to be equal.

union fu
{
  float f;
  unsigned u;
};

unsigned nondet_unsigned(void);

int main()
{
  int rm;
  __CPROVER_rounding_mode = rm;

  // Write the operands through .u: the .f view of a union member that was
  // never written is not tied to its .u view.
  union fu a, b, c, d, p, q;
  a.u = nondet_unsigned();
  b.u = nondet_unsigned();
  c.u = nondet_unsigned();
  d.u = nondet_unsigned();
  __CPROVER_assume(c.u == a.u && d.u == b.u);

  p.f = a.f * b.f;
  q.f = c.f * d.f;
  __CPROVER_assert(p.u == q.u, "equal operands, same rounding mode");

  return 0;
}
