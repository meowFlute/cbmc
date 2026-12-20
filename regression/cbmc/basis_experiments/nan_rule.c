// X4 (--dyadic-class-lemmas): the IEEE NaN rule of multiplication,
// isnan(a*b) <-> isnan(a) || isnan(b) || 0*inf || inf*0. Must hold.
int main()
{
  float a, b;
  float p = a * b;
  _Bool rule = __CPROVER_isnanf(a) || __CPROVER_isnanf(b) ||
               (a == 0.0f && __CPROVER_isinff(b)) ||
               (__CPROVER_isinff(a) && b == 0.0f);
  __CPROVER_assert(__CPROVER_isnanf(p) == rule, "NaN rule of *");
  return 0;
}
