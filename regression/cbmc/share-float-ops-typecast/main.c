#include <assert.h>

int main()
{
  float f;
  int i;
  float g = f;
  int j = i;

  assert((double)f == (double)g || f != f);
  assert((float)i == (float)j);
  assert((int)(f * 0.5f) == (int)(g * 0.5f) || f != f || f > 1e9f || f < -1e9f);

  return 0;
}
