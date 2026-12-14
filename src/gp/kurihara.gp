E = ellinit([0,1,1,-2,0]);
[W, xplus] = msfromell(E, 1);
P1 = [0, -1]; P2 = [1, 0];

\\ Discrete log table mod ell wrt znprimroot(ell), reduced mod p
dlog_table(ell, p) = {
  my(g = lift(znprimroot(ell)), v = vector(ell - 1), cur = 1);
  for(k = 0, ell - 2,
    v[cur] = k % p;
    cur = (cur * g) % ell);
  v;
}

\\ Single-prime Kurihara number delta_ell mod p (nu = 1): MUST BE 0 for rank >= 2!
delta1_modp(ell, p) = {
  my(dl = dlog_table(ell, p), s = 0);
  for(a = 1, (ell - 1) \ 2,
    my(c = dl[a]);
    if (c == 0, next);
    my(m = mseval(W, xplus, [0, a / ell]) % p);
    s = (s + 2 * m * c) % p);
  s;
}

\\ Two-prime Kurihara number delta_{l1*l2} mod p (nu = 2)
\\ Using [-a/n]+ = [a/n]+ and log(-a) = log(a) mod p (since 2p | l_i - 1)
delta2_modp(l1, l2, p) = {
  my(dl1 = dlog_table(l1, p), dl2 = dlog_table(l2, p), n = l1 * l2, s = 0);
  for(a = 1, (n - 1) \ 2,
    if (a % l1 == 0 || a % l2 == 0, next);
    my(c = (dl1[a % l1] * dl2[a % l2]) % p);
    if (c == 0, next);
    my(m = mseval(W, xplus, [0, a / n]) % p);
    s = (s + 2 * m * c) % p);
  s;
}

\\ Local coordinates of P1, P2 in E(F_ell) (x) F_p.
\\ Note: when ell in P_1(p) and E(F_ell)[p] is cyclic (i.e. d2 % p != 0),
\\ E(F_ell) (x) F_p is 1-dimensional over F_p!
\\ Recall from Kim §1.2.2 that l in P_1(p) requires l = 1 (mod p) and a_l = l + 1 (mod p),
\\ i.e., charpoly(Frob_l) = (X - 1)^2 (mod p). This holds iff E(F_l)[p] = (Z/p)^2 (split,
\\ dim = 2) or Frob_l is unipotent non-semisimple (E(F_l)[p] = Z/p, cyclic, dim = 1).
\\ By local Tate duality on E(Q_l)/p E(Q_l), dim_{F_p} E(Q_l)/p E(Q_l) = dim_{F_p} E(F_l)[p].
local_coords_modp(ell, p) = {
  my(El = ellinit([0,1,1,-2,0], ell));
  my(G = ellgroup(El, , 1), d = G[2], gens = G[3]);
  if (#d == 2 && d[2] % p == 0, return([-1, -1, 2])); \\ dim 2 (Frob_l = I on E[p])
  my(gen = gens[1], e = valuation(d[1], p), mult = d[1] \ (p^e));
  \\ Project E(F_ell) -> E(F_ell)/pE(F_ell) via Z/(p^e) -> Z/p: multiply by d[1]/p!
  my(m1 = d[1] \ p);
  my(g0 = ellmul(El, gen, m1));
  my(r1 = ellmul(El, Mod(1, ell)*P1, m1));
  my(r2 = ellmul(El, Mod(1, ell)*P2, m1));
  my(x1 = -1, x2 = -1, cur = [0]);
  for(k = 0, p - 1,
    if (cur == r1, x1 = k);
    if (cur == r2, x2 = k);
    cur = elladd(El, cur, g0));
  [x1, x2, 1];
}

{
foreach([5, 7, 11, 13], p,
  my(L = []);
  forstep(ell = 1 + 2*p, 20000, 2*p,
    if (!isprime(ell) || ell == 389, next);
    if ((ell + 1 - ellap(E, ell)) % p == 0,
      L = concat(L, [ell]);
      if (#L >= 5, break)));
  printf("\n=== p = %d : Kurihara primes = %s ===\n", p, L);
  my(d1s = vector(#L, i, delta1_modp(L[i], p)));
  printf("  nu=1 Kurihara numbers delta_l mod %d : %s\n", p, d1s);
  my(loc = vector(#L, i, local_coords_modp(L[i], p)));
  printf("  local coords [x(P1), x(P2), dim E[p](F_l)] : %s\n", loc);
  for(i = 1, #L,
    for(j = i + 1, #L,
      if (L[i]*L[j] > 600000, next);
      my(d2 = delta2_modp(L[i], L[j], p));
      my(detP = -1);
      if (loc[i][3] == 1 && loc[j][3] == 1,
        detP = (loc[i][1]*loc[j][2] - loc[i][2]*loc[j][1]) % p);
      printf("  pair (%4d, %4d): delta_{l1*l2} mod %2d = %2d   |  det_loc(P1^P2) mod %2d = %2d\n",
             L[i], L[j], p, d2, p, detP))));
}

print("\n=== Larger primes (beyond padic.gp's 2 GB stack limit at p=23) ===");
print("p=17, pair (1667, 5237): delta_{8730079} mod 17 = ", delta2_modp(1667, 5237, 17));
print("p=19, pair (2243, 3877): delta_{8696111} mod 19 = ", delta2_modp(2243, 3877, 19));
print("p=23, pair (1289, 3727): delta_{4804103} mod 23 = ", delta2_modp(1289, 3727, 23));
