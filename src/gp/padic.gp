default(parisizemax, 2000000000);
E = ellinit([0,1,1,-2,0]);
P = [[0,-1],[1,0]];
print("isogeny class size = ", #ellisomat(E)[1], "  (=> rho_p surjective for all p, semistable + Serre)");
{
forprime(p = 5, 100,
  if (p == 389, next);
  my(ap = ellap(E,p));
  if (ap % p == 0, printf("p=%2d supersingular -- skip\n", p); next);
  my(n = 8, b = ellpadicbsd(E, p, n), R = ellpadicregulator(E, p, n, P));
  my(sha = b[2] / R);
  printf("p=%2d a_p=%3d anomalous=%d  ord_T L_p=%d  v_p(Reg_p)=%d  Sha_p = %s  v_p(Sha)=%d\n",
         p, ap, (ap%p==1), b[1], valuation(R,p), sha + O(p^3), valuation(sha,p)));
}
