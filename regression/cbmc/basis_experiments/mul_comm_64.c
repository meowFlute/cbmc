#include <stdint.h>

// foc_02l: int32 operands, widened product, commuted. The swapped operands
// reach the formula (checked with --show-vcc: neither the front end nor the
// simplifier sorts the operands). Separate nondet copies (x = a) would not
// work for --polynorm: symbols are atoms, keyed structurally.
int main()
{
  int32_t a, b;
  int64_t p = (int64_t)a * (int64_t)b;
  int64_t q = (int64_t)b * (int64_t)a;
  __CPROVER_assert(p == q, "multiplication commutes");
  return 0;
}
