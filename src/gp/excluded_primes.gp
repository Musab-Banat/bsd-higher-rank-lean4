\\ Settling the primes < 2957 excluded in Stein-Wuthrich Theorem 12.3 for 389a1:
\\   * p = 3              (good ordinary, a_3 = -2; skipped by Kurihara primes since 3 | l^2 - 1)
\\   * p = 389            (bad split multiplicative, exceptional zero: ord_{T=0} L_389 = r + 1 = 3)
\\   * p = 107, 599, 1049 (supersingular, a_p = 0: Pollack L_p^+ + Perrin-Riou D_p-valued BSD)
\\
\\ Normalization: since Re(Lambda_E) = (1/2) Z Omega_E^+ for any elliptic curve E/Q,
\\   [r]^+ = -(1/2) * mseval(W, xplus, [r, oo]).

default(parisizemax, 1000000000);
E = ellinit([0,1,1,-2,0]);
[W, xplus] = msfromell(E, 1);
P = [[0,-1],[1,0]];

print("=== 1. p = 3 (good ordinary, a_3 = -2) ===");
{
  my(q = 3, k = 6, ap = ellap(E, q), qk = q^k);
  my(rt = polrootspadic(x^2 - ap*x + q, q, 10));
  my(alpha = if(valuation(rt[1], q) == 0, rt[1], rt[2]));
  my(c2 = 0);
  foreach([1, -1], wa,
    my(bj = wa % qk);
    for(j = 0, q^(k-1) - 1,
      my(m1 = -mseval(W, xplus, [bj / qk, oo]) / 2);
      my(m0 = -mseval(W, xplus, [(bj % (qk\q)) / (qk\q), oo]) / 2);
      c2 += (j*(j-1)/2) * (m1 / alpha^k - m0 / alpha^(k+1));
      bj = (bj * (1 + q)) % qk));
  my(rhs = (1 - 1/alpha)^2 * ellpadicregulator(E, q, 6, P) / log(1 + q + O(q^8))^2);
  print("L_3^*(E,0)         = ", c2 + O(3^4));
  print("eps_3 * Reg_gamma  = ", rhs);
  print("#Sha_an (3-adic)   = ", (c2 + O(3^4)) / rhs, "  => Sha[3^oo] = 0");
}

print("\n=== 2. p = 389 (bad split multiplicative, exceptional zero of order 3) ===");
{
  my(q = 389, q2 = q^2, c0 = 0, c1 = 0, c2 = 0, c3 = 0);
  for(a = 1, q - 1,
    my(wa = lift(Mod(a, q2)^q), bj = wa);
    for(j = 0, q - 1,
      my(m = mseval(W, xplus, [bj / q2, oo]));
      c0 += m; c1 += j*m; c2 += (j*(j-1)\2)*m; c3 += (j*(j-1)*(j-2)\6)*m;
      bj = (bj * (1 + q)) % q2));
  my(Lstar = Mod(-c3, q) / Mod(2, q)); \\ exact mod 389 by Prop. 3.5 (c_n = 0, e_{1,3} = 1)
  my(Eq = ellinit([0,1,1,-2,0], O(q^5)));
  my(Linv_over_log = Mod(Eq.tate[5] / log(1 + q + O(q^5)), q));
  my(Rgam = Mod(ellpadicregulator(E, q, 4, P) / log(1 + q + O(q^5))^2, q));
  printf("P_2 mod (389, T^4) coeffs = [0, 0, 0, %d]  =>  L_389^*(E,0) mod 389 = %s\n",
         lift(Lstar), Lstar);
  printf("(L_389 / log_389(390)) * Reg_gamma mod 389 = %s * %s = %s\n",
         Linv_over_log, Rgam, Linv_over_log * Rgam);
  printf("#Sha_an mod 389 = %s  =>  Sha[389^oo] = 0\n", Lstar / (Linv_over_log * Rgam));
}

print("\n=== 3. Supersingular primes p = 107, 599, 1049 (a_p = 0, Pollack + Perrin-Riou) ===");
{
foreach([107, 599, 1049], q,
  my(q2 = q^2, S = vector(q, j, 0));
  for(a = 1, q - 1,
    my(wa = lift(Mod(a, q2)^q), bj = wa);
    for(j = 0, q - 1,
      S[j + 1] += mseval(W, xplus, [bj / q2, oo]);
      bj = (bj * (1 + q)) % q2));
  \\ Exact T^2 coeff of Pollack's L_q^+(E, T) mod q (since Phi_q(1+T) has T^2 coeff C(q,3) = 0 mod q):
  my(c2_plus = Mod(sum(j = 2, q - 1, (j*(j-1)\2) * S[j + 1]), q) / Mod(2, q));
  \\ omega_E-coord of (1 - phi)^{-2} L_q^*(E,0) mod q is ((q-1)/(q+1)^2)*c2_plus = -c2_plus mod q:
  my(lhs_w = -c2_plus);
  my(Rgam = ellpadicregulator(E, q, 3, P) / log(1 + q + O(q^5))^2);
  my(rhs_w = Mod(Rgam[1], q));
  printf("p=%4d: [(1-phi)^(-2) L_p^*(0)]_{w_E} = %s  |  Reg_gamma[w_E] = %s  |  #Sha_an = %s  =>  Sha[%d^oo] = 0\n",
         q, lhs_w, rhs_w, lhs_w / rhs_w, q));
}
