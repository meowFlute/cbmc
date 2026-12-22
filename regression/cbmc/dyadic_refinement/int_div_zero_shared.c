int nondet_int(void);

int main(void)
{
  int a = nondet_int(), c = nondet_int();
  int u = a, v = c;
  // x and y divide the same operand literals; when c == 0 the exact divider
  // leaves each quotient unconstrained, so they may differ and the results
  // must not be shared.
  int x = a / c;
  int y = u / v;
  __CPROVER_assert(x == y, "division by zero is not a function");
  return 0;
}
