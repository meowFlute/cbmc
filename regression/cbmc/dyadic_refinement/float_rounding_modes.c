#include <assert.h>
#include <stdint.h>

extern int __CPROVER_rounding_mode;

static uint32_t fbits(float f)
{
  union
  {
    float f;
    uint32_t u;
  } u;
  u.f = f;
  return u.u;
}

int main(void)
{
  float x, y;
  __CPROVER_assume(x == 1.0f);
  __CPROVER_assume(y == -1.0f);

  __CPROVER_rounding_mode = 1; // ROUND_TO_MINUS_INF
  float r_minf = x + y;
  assert(fbits(r_minf) == 0x80000000u);

  __CPROVER_rounding_mode = 0; // ROUND_TO_EVEN
  float r_even = x + y;
  assert(fbits(r_even) == 0x00000000u);

  // Dynamic rounding mode on same symbolic operands.
  int rm;
  __CPROVER_assume(rm == 1 || rm == 2);
  __CPROVER_rounding_mode = rm;
  float a = 1.0f, b = 0x1.0p-25f;
  float s = a + b;
  if(rm == 2) // ROUND_TO_PLUS_INF
    assert(s > 1.0f);
  else
    assert(s == 1.0f);
  return 0;
}
