extern float g[16];
extern float y0;
float chain_b(void)
{
  return ((((((((((((((((y0 * g[0]) * g[1]) * g[2]) * g[3]) * g[4]) * g[5]) *
                     g[6]) *
                    g[7]) *
                   g[8]) *
                  g[9]) *
                 g[10]) *
                g[11]) *
               g[12]) *
              g[13]) *
             g[14]) *
          g[15]);
}
