#include <assert.h>
#include <math.h>

int main(void)
{
  float a = 1.0f + 0x1.0p-23f;
  float b = 1.0f + 0x1.0p-23f;
  float c = -(1.0f + 0x1.0p-22f);
  float r = fmaf(a, b, c);
  // Exact (1 + 2^-23)^2 - (1 + 2^-22) = 2^-46 (FMA single-rounding exact!).
  assert(r == 0x1.0p-46f);

  float x, y;
  __CPROVER_assume(x >= 1.0f && x <= 2.0f);
  __CPROVER_assume(y >= 1.0f && y <= 2.0f);
  float rf = fmaf(x, y, -1.0f);
  assert(rf >= 0.0f && rf <= 3.0f);
  return 0;
}
