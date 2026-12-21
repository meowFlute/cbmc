// The approximations of a*b and b*a have the same operand literals, up to
// the order, so --refine-congruence gives them one result.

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
  q.f = c ? b * a : a * b;
  __CPROVER_assert(p.u == q.u, "a*b and b*a agree bit for bit");

  return 0;
}
