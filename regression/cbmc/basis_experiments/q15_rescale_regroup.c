#include <stdint.h>

// X2 (--polynorm-shifts): Q15 rescales of commuted products agree.
int main()
{
  int16_t a, b, c;
  int32_t r1 = (((int32_t)a * b) >> 15) * c;
  int32_t r2 = (((int32_t)b * a) >> 15) * c;
  __CPROVER_assert(r1 == r2, "Q15 rescale of a*b and b*a agree");
  return 0;
}
