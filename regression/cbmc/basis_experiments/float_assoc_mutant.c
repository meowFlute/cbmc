#include <stdint.h>

// Critical soundness control: float addition is not associative, so this
// must FAIL. A ring normal form applied to floats would wrongly prove it.
union bits
{
  float f;
  uint32_t u;
};

int main()
{
  float a, b, c;
  union bits u, v;
  u.f = (a + b) + c;
  v.f = a + (b + c);
  __CPROVER_assert(u.u == v.u, "float addition is associative (it is not)");
  return 0;
}
