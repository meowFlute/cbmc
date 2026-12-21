// Mutant of refine-topo-taint: 2 * 3 * 5 is not 31.

int main()
{
  unsigned x, y, z;

  unsigned p = x * y;
  unsigned q = p * z;
  __CPROVER_assert(x != 2 || y != 3 || z != 5 || q == 31, "2 * 3 * 5");

  return 0;
}
