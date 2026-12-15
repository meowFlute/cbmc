#include <assert.h>
#include <math.h>

int main(void)
{
  float x;
  __CPROVER_assume(x >= 0.0f && x <= 1.0f);
  float s = sinf(x);
  float c = cosf(x);
  float norm2 = s * s + c * c;
  // Local MRA splits on [0, 1] tighten sin^2 + cos^2 near 1.0.
  assert(norm2 >= 0.85f && norm2 <= 1.15f);

  float u;
  __CPROVER_assume(u >= 0.0f && u <= 0.5f);
  float eu = expf(u);
  // exp(u) >= 1 + u holds tightly on [0, 0.5].
  assert(eu >= 0.99f + u * 0.99f);
  return 0;
}
