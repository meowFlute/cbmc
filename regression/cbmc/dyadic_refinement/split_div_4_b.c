extern float v[4];
extern float d[4];
extern float y0;
float chain_b(void)
{
  return (
    (v[3] - ((v[2] - ((v[1] - ((v[0] - y0) / d[0])) / d[1])) / d[2])) / d[3]);
}
