int main()
{
  unsigned char x, y;
  _Bool c;

  unsigned char p = (unsigned char)(x * y);
  unsigned char q = (unsigned char)((c ? x : y) * (c ? y : x));
  __CPROVER_assert(p == q, "8-bit product commutes via exact circuit fallback");

  return 0;
}
