// The exact floating-point circuits return unconstrained bits for a rounding
// mode outside 0, ..., 4, so two multiplications of the same operands need
// not agree then, and the assertion fails for such a rounding mode. c and d
// have the same literals as a and b, so --refine-congruence must not let the
// two products share a result.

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
