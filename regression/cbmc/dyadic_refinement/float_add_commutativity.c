extern float nondet_float(void);

int main(void)
{
  float x = nondet_float();
  float y = nondet_float();

  float golden = x + y;
  float mirrored = y + x;

  __CPROVER_assert(
    (golden == mirrored) || (golden != golden && mirrored != mirrored),
    "float add commutes");

  return 0;
}
