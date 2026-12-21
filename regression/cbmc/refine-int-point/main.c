// With --refine-int-point, a spurious value of an integer product is first
// excluded by a point lemma (x == 3 && y == 5) => x * y == 15, and the
// multiplier and divider circuits are only added after a few such lemmas.
// 8-bit operands keep the final exact check (the division identity) cheap.

typedef unsigned __CPROVER_bitvector[8] u8;

int main()
{
  u8 x, y;

  u8 p = x * y;
  u8 q = x / y;
  u8 r = x % y;
  __CPROVER_assert(x != 3 || y != 5 || p == 15, "3 * 5");
  __CPROVER_assert(x != 17 || y != 5 || (q == 3 && r == 2), "17 / 5, 17 % 5");
  __CPROVER_assert(y == 0 || (u8)(q * y + r) == x, "division identity");

  return 0;
}
