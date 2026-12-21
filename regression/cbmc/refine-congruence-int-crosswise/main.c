// x*y and (c ? x : y) * (c ? y : x) have the same operand values in a model,
// in the same order if c holds and in the opposite order otherwise. Without
// congruence the solver has to compare two 32-bit multipliers.

int main()
{
  unsigned x, y;
  _Bool c;

  unsigned p = x * y;
  unsigned q = (c ? x : y) * (c ? y : x);
  __CPROVER_assert(p == q, "product does not depend on the operand order");

  return 0;
}
