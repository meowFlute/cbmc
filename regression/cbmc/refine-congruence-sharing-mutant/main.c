// Mutant of refine-congruence-sharing: one operand of the second product is
// replaced, so the products are not shared.

union fu
{
  float f;
  unsigned u;
};

int main()
{
  float a, b;
  _Bool c;
  union fu p, q;

  p.f = a * b;
  q.f = c ? b * a : a * a;
  __CPROVER_assert(p.u == q.u, "products differ");

  return 0;
}
