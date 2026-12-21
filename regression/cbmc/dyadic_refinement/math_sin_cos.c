#include <assert.h>
#include <math.h>

int main(void)
{
  float x;
  __CPROVER_assume(x >= 0.0f && x <= 1.0f);
  float s = sinf(x);
  float c = cosf(x);
  assert(s >= 0.0f && s <= 0.85f);
  assert(c >= 0.54f && c <= 1.0f);

  double xd;
  __CPROVER_assume(xd >= -0.5 && xd <= 0.5);
  double sd = sin(xd);
  double cd = cos(xd);
  assert(sd >= -0.48 && sd <= 0.48);
  assert(cd >= 0.87 && cd <= 1.0);
  return 0;
}
