// Copy of ../dyadic_refinement/int_q15_mult.c, run with --dyadic-lsb-cells:
// an MSB-type property that the LSB slices must not break.
#include <assert.h>
#include <stdint.h>

int main(void)
{
  int16_t a, b;
  __CPROVER_assume(a >= -16384 && a <= 16384);
  __CPROVER_assume(b >= -16384 && b <= 16384);
  int32_t prod = ((int32_t)a * (int32_t)b) >> 15;
  assert(prod >= -8192 && prod <= 8192);
  return 0;
}
