// Mutant of refine-congruence-float-crosswise: the sum uses b twice if c does
// not hold.

union fu
{
  float f;
  unsigned u;
};

int main()
{
  float a, b;
  _Bool c;
  union fu r, s;

  r.f = a + b;
  s.f = (c ? a : b) + (c ? b : b);
  __CPROVER_assert(r.u == s.u, "sums differ");

  return 0;
}
