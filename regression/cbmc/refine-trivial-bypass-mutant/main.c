// Mutant of refine-trivial-bypass: x * 2 is not x + x + x.

int main()
{
  float x;

  __CPROVER_assert(
    __CPROVER_isnanf(x) || x * 2.0f == x + x + x, "x * 2 == x + x + x");

  return 0;
}
