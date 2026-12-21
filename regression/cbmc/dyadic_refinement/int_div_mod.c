#include <assert.h>
#include <stdint.h>

int main(void)
{
  int32_t x, y;
  __CPROVER_assume(x >= -1000 && x <= 1000);
  __CPROVER_assume(y >= 3 && y <= 17);
  int32_t q = x / y;
  int32_t r = x % y;
  assert(q >= -334 && q <= 334);
  assert(r > -17 && r < 17);

  uint32_t ux, uy;
  __CPROVER_assume(ux <= 500u);
  __CPROVER_assume(uy >= 5u && uy <= 25u);
  uint32_t uq = ux / uy;
  uint32_t ur = ux % uy;
  assert(uq <= 100u);
  assert(ur < uy);

  // Unsigned division/modulo with MSB == 1 (tests unsigned unpacking).
  uint32_t big_x, big_y;
  __CPROVER_assume(big_x >= 0x80000000u && big_x <= 0x80000100u);
  __CPROVER_assume(big_y >= 10u && big_y <= 20u);
  uint32_t big_q = big_x / big_y;
  uint32_t big_r = big_x % big_y;
  assert(big_q >= 0x06666666u && big_q <= 0x0CCCCCE6u);
  assert(big_r < big_y);
  return 0;
}
