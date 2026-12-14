default(parisizemax, 1000000000);
E = ellinit([0,1,1,-2,0]);
P = [[0,-1],[1,0]];
cnt=0; high_val=List(); low_val=List(); ss=List(); anom=List();
{
forprime(p = 5, 3000,
  if (p == 389, next);
  my(ap = ellap(E,p));
  if (ap % p == 0, listput(ss,p); next);
  my(is_anom = ((p + 1 - ap) % p == 0));
  if (is_anom, listput(anom, p));
  my(R = ellpadicregulator(E, p, 3, P), v = valuation(R,p) - 2);
  cnt++;
  if (v < 0, listput(low_val, [p, v, is_anom]));
  if (v > 0, listput(high_val, [p, v, is_anom])));
}
print("ordinary primes 5<=p<=3000 (p!=389): ", cnt);
print("supersingular primes <=3000: ", Vec(ss));
print("anomalous primes <=3000 (a_p=1): ", Vec(anom));
print("v_p(Reg_p) < 2 : ", Vec(low_val));
print("v_p(Reg_p) > 2 : ", Vec(high_val));
