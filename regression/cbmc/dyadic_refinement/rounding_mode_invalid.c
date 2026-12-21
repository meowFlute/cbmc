// The exact floating-point circuits return unconstrained bits for a rounding
// mode outside 0, ..., 4, so two multiplications of the same operands need
// not agree then, and the assertion fails for such a rounding mode. The
// structural sharing and the congruence lemmas of --refine-dyadic must not
// force the two results to be equal.

union fu
{
  float f;
  unsigned u;
};

int main()
{
  int rm;
  __CPROVER_rounding_mode = rm;

  float a, b;
  float c = a, d = b;
  union fu p, q;

  p.f = a * b;
  q.f = c * d;
  __CPROVER_assert(p.u == q.u, "same operands, same rounding mode");

  return 0;
}
