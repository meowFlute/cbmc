extern float nondet_float(void);

int main(void)
{
  float x = nondet_float();
  float stepwise = x;
  for(int i = 0; i < 16; i++)
    stepwise = stepwise * 2.0f;

  float oneshot = x * 65536.0f;
  __CPROVER_assert(
    (stepwise == oneshot) || (stepwise != stepwise && oneshot != oneshot),
    "stepwise scaling equals one-shot scaling");

  return 0;
}
