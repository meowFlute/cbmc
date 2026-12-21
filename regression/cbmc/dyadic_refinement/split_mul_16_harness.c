float g[16];
float y0;
float nondet_float(void);
float chain_a(void);
float chain_b(void);
void harness(void)
{
  y0 = nondet_float();
  __CPROVER_assume(y0 >= -40.0f && y0 <= 1100.0f);
  for(int i = 0; i < 16; i++)
  {
    g[i] = nondet_float();
    __CPROVER_assume(g[i] >= 0.0f && g[i] <= 1.0f);
  }
  union
  {
    float f;
    unsigned int u;
  } ra, rb;
  ra.f = chain_a();
  rb.f = chain_b();
  __CPROVER_assert(ra.u == rb.u, "both copies bit-equal");
}
