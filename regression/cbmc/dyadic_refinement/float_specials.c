#include <assert.h>
#include <math.h>
#include <stdint.h>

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
  float pzero = 0.0f;
  float nzero = -0.0f;
  float inf = INFINITY;
  float ninf = -INFINITY;
  float nanv = NAN;

  assert(fbits(nzero + nzero) == 0x80000000u);
  assert(fbits(pzero + nzero) == 0x00000000u);
  assert(fbits(nzero * 2.0f) == 0x80000000u);
  assert(isnan(inf + ninf));
  assert(isnan(0.0f * inf));
  assert(isnan(0.0f / 0.0f));
  assert(isnan(nanv + 1.0f));
  assert(1.0f / pzero == inf);
  assert(1.0f / nzero == ninf);
  assert(isinf(3.0e38f * 3.0e38f));

  // Nondet special-class check (must allow NaN when x can be 0 and y can be Inf).
  float x, y;
  __CPROVER_assume(x == 0.0f || x == 1.0f);
  __CPROVER_assume(y == INFINITY || y == 2.0f);
  assert(!isnan(x * y)); // Expected FAILURE when x=0, y=Inf.
  return 0;
}
