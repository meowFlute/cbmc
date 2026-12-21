#include <string.h>

extern float nondet_float(void);

#define N 64

static void swap_pairs(unsigned char *b)
{
  for(int i = 0; i < N; i++)
  {
    unsigned char t = b[i * 4];
    b[i * 4] = b[i * 4 + 3];
    b[i * 4 + 3] = t;
    t = b[i * 4 + 1];
    b[i * 4 + 1] = b[i * 4 + 2];
    b[i * 4 + 2] = t;
  }
}

int main(void)
{
  float in[N], out[N];
  unsigned char buf[N * 4];

  for(int i = 0; i < N; i++)
    in[i] = nondet_float();

  memcpy(buf, in, sizeof(in));
  swap_pairs(buf);
  swap_pairs(buf);
  memcpy(out, buf, sizeof(out));

  for(int i = 0; i < N; i++)
    __CPROVER_assert(
      memcmp(&in[i], &out[i], 4) == 0, "value survives round trip");

  return 0;
}
