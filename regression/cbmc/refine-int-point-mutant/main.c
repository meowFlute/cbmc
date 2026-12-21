// Mutant of refine-int-point: wrong products and quotients.

int main()
{
  unsigned x, y;

  unsigned p = x * y;
  __CPROVER_assert(x != 3 || y != 5 || p == 16, "3 * 5 is not 16");

  return 0;
}
