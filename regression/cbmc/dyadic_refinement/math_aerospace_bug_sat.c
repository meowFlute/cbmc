#include <assert.h>
#include <math.h>

int main(void)
{
  float roll;
  __CPROVER_assume(roll >= -0.5f && roll <= 0.5f);
  float lat_factor = tanf(roll);
  assert(fabsf(lat_factor) <= 0.55f);

  float vn;
  float ve;
  __CPROVER_assume(vn >= 40.0f && vn <= 80.0f);
  __CPROVER_assume(ve >= 30.0f && ve <= 60.0f);
  float ground_speed = hypotf(vn, ve);
  float course = atan2f(ve, vn);
  assert(ground_speed >= 49.9f && ground_speed <= 100.1f);
  assert(course >= 0.35f && course <= 0.99f);

  float climb_ratio;
  __CPROVER_assume(climb_ratio >= -0.3f && climb_ratio <= 0.3f);
  float fpa = asinf(climb_ratio);
  float err = fabsf(fpa - climb_ratio);
  // Bug: small-angle approximation error reaches ~0.00469 rad at climb_ratio = 0.3.
  assert(err <= 0.002f);
  return 0;
}
