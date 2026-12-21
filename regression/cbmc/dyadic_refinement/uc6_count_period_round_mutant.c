#include <stdint.h>
float nondet_float(void);
uint32_t nondet_u32(void);

static float limit(float lo, float v, float hi)
{
  float t = (v > hi) ? hi : v;
  return (t < lo) ? lo : t;
}

static void durations_a(const uint32_t c[], float period, uint32_t out[])
{
  for(int i = 0; i < 5; i++)
  {
    float t = limit(0.0f, (float)c[i] * period, (float)4294967295U) + 0.5f;
    int32_t r;
    if(t >= 2147483648.0f)
      r = INT32_MAX;
    else if(t < -2147483648.0f)
      r = INT32_MIN;
    else if(t != t)
      r = INT32_MAX;
    else
      r = (int32_t)t;
    out[i] = (r < 0) ? 0u : (uint32_t)r;
  }
}

static void durations_b(const uint32_t c[], float period, uint32_t out[])
{
  for(int i = 0; i < 5; i++)
  {
    float p = (float)c[i] * period;
    float t;
    if((float)4294967295U < p)
      t = (float)4294967295U;
    else
      t = p;
    if(0.0f > t)
      t = 0.0f;
    t = t + 0.25f; /* MUTANT: must FAIL */
    int32_t r;
    if(t < 2147483648.0f)
      r = (t >= -2147483648.0f) ? (int32_t)t : INT32_MIN;
    else
      r = INT32_MAX;
    if(r < 0)
      r = 0;
    out[i] = (uint32_t)r;
  }
}

void harness(void)
{
  uint32_t c[5], a[5], b[5];
  float period = nondet_float();
  for(int i = 0; i < 5; i++)
    c[i] = nondet_u32();
  durations_a(c, period, a);
  durations_b(c, period, b);
  for(int i = 0; i < 5; i++)
    __CPROVER_assert(a[i] == b[i], "durations equal");
}
