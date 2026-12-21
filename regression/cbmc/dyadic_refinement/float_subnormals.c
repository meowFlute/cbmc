#include <assert.h>
#include <math.h>

int main(void)
{
  float x;
  __CPROVER_assume(x > 0.0f && x <= 0x1.0p-130f);
  float y = x * 2.0f;
  assert(y > 0.0f && y <= 0x1.0p-129f);

  float z = x * 0.25f;
  assert(z >= 0.0f && z <= 0x1.0p-132f);
  return 0;
}
