#include <assert.h>
#include <math.h>

int main(void)
{
  float x;
  __CPROVER_assume(x >= -3.14159f && x <= 3.14159f);
  float s = sinf(x);
  float c = cosf(x);
  float norm2 = s * s + c * c;
  assert(norm2 >= 0.95f && norm2 <= 1.05f);
  return 0;
}
