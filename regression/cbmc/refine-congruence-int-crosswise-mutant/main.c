// Mutant of refine-congruence-int-crosswise: the second factor is y if c does
// not hold, so the products differ.

int main()
{
  unsigned x, y;
  _Bool c;

  unsigned p = x * y;
  unsigned q = (c ? x : y) * (c ? y : y);
  __CPROVER_assert(p == q, "products differ");

  return 0;
}
