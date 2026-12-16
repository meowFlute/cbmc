/* UC7: the same sum-then-product is computed twice; the second copy reads the
   sum through a different variable. Unconstrained float inputs. Outputs must
   be bit-equal. */
float nondet_float(void);

float in[4], w;
float sum_a, out_a; /* reference */
float sum_b, out_b; /* candidate */

static void reference(void)
{
  sum_a = in[0] + in[1] + in[2] + in[3];
  out_a = sum_a * 3.7f * w;
}

static void candidate(void)
{
  float s = in[0] + in[1] + in[2] + in[3];
  sum_b = s;
  out_b = s * 3.7f * w;
}

void harness(void)
{
  for(int i = 0; i < 4; i++)
    in[i] = nondet_float();
  w = nondet_float();
  reference();
  candidate();
  union
  {
    float f;
    unsigned int u;
  } x, y;
  x.f = out_a;
  y.f = out_b;
  __CPROVER_assert(x.u == y.u, "products bit-equal");
}
