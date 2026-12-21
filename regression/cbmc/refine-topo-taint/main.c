// The second product depends on the result of the first one, so with
// --refine-topo-taint it is only refined once the first one is exact.

int main()
{
  unsigned x, y, z;

  unsigned p = x * y;
  unsigned q = p * z;
  __CPROVER_assert(x != 2 || y != 3 || z != 5 || q == 30, "2 * 3 * 5");

  float a, b, c;
  float r = a * b;
  float s = r * c;
  __CPROVER_assert(
    a != 2.0f || b != 3.0f || c != 5.0f || s == 30.0f, "2.0 * 3.0 * 5.0");

  return 0;
}
