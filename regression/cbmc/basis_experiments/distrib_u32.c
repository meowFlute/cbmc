#include <stdint.h>

int main()
{
  uint32_t a, b, c;
  uint32_t l = a * (b + c);
  uint32_t r = a * b + a * c;
  __CPROVER_assert(l == r, "distributivity");
  return 0;
}
