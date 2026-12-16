extern float v[8];
extern float d[8];
extern float y0;
float chain_a(void)
{
  return (
    (v[7] -
     ((v[6] -
       ((v[5] -
         ((v[4] -
           ((v[3] - ((v[2] - ((v[1] - ((v[0] - y0) / d[0])) / d[1])) / d[2])) /
            d[3])) /
          d[4])) /
        d[5])) /
      d[6])) /
    d[7]);
}
