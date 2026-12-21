// With --refine-trivial-bypass, floating-point operations with a trivial
// constant operand are not abstracted but converted exactly.

int main()
{
  float x;

  __CPROVER_assert(__CPROVER_isnanf(x) || x * 2.0f == x + x, "x * 2 == x + x");
  __CPROVER_assert(__CPROVER_isnanf(x) || x * 1.0f == x, "x * 1 == x");
  __CPROVER_assert(__CPROVER_isnanf(x) || x / 1.0f == x, "x / 1 == x");
  __CPROVER_assert(
    __CPROVER_isnanf(x) || __CPROVER_isinff(x) || x + 0.0f == x || x == 0.0f,
    "x + 0 == x");

  return 0;
}
