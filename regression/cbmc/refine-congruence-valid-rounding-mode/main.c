// With a non-constant but valid rounding mode, equal operands and the same
// rounding mode give equal results. --refine-congruence adds the lemma with
// the model's rounding mode in the premise.

union fu
{
  float f;
  unsigned u;
};

unsigned nondet_unsigned(void);

int main()
{
  int rm;
  __CPROVER_assume(rm >= 0 && rm <= 4);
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
