\\ Fast O(log p) anomalous p-adic regulator scanner for E = 389a1 across ALL 195
\\ anomalous good ordinary primes (a_p = 1, #E(F_p) = p) in [5 .. 62,000,000].
\\
\\ Mathematical key:
\\   At an anomalous prime (a_p = 1, #E(F_p) = p), E(Q) (x) Z_p has a rank-1 formal-group
\\   kernel Z_p * Q_0 subset E_1(Q_p) (h_p(Q_0) = O(p^1), log_E(Q_0) = O(p^1)) and a
\\   complement Q_1 (h_p(Q_1) = O(p^(-1)), log_E(Q_1) = O(p^0)), so the generic valuation is
\\   v_p(Reg_p) = 0 (canceling with v_p((1 - alpha^(-1))^2 / log_p(gamma)^2) = +2 - 2 = 0 in c_2(L_p)).
\\   Moreover, in det(A + s_2 * L), the linear s_2 coefficient has valuation >= +1:
\\     v_p(A_{00} l_1^2) >= 1+0 = 1,  v_p(A_{11} l_0^2) >= -1+2 = 1,  v_p(2 A_{01} l_0 l_1) >= 0+1+0 = 1.
\\   Therefore Reg_p(389a1/Q) mod p is 100% INDEPENDENT of s_2 = e_2 / 12!
\\
\\ First cross-checks our O(log p) mod-p^6 formula (with s_2 = 0) against PARI's exact
\\ ellpadicregulator(E, p, 6, [P1, P2]) on the first 8 anomalous primes (<= 48,859),
\\ then scans all primes up to 62,000,000.

default(parisize, 1500M);
E = ellinit([0,1,1,-2,0]);
P1 = [0,-1]; P2 = [1,0]; P12 = [-1,1];

geom_ha_anom(Q, q) = {
  \\ At a_p = 1, #E(F_q) = q, so mult = q sends every point into E_1(Q_q)!
  \\ Working mod q^6 handles even the case v_q(z(q*Q)) = 2 cleanly up to O(q^3).
  my(prec = 6, mult = q);
  my(Eq = ellinit([0,1,1,-2,0], O(q^prec)));
  my(Qp = [Q[1] + O(q^prec), Q[2] + O(q^prec)]);
  my(R0 = Qp, R1 = ellmul(Eq, Qp, 2));
  my(d0 = 1 + O(q^prec), d1 = 2*Qp[2] + 1);
  my(bits = binary(mult));
  for(i = 2, #bits,
    my(nd_even0 = d0^4 * (2*R0[2] + 1));
    my(nd_even1 = d1^4 * (2*R1[2] + 1));
    my(nd_odd   = d0^2 * d1^2 * (R0[1] - R1[1]));
    if(bits[i] == 0,
      R1 = elladd(Eq, R0, R1); R0 = ellmul(Eq, R0, 2);
      d1 = nd_odd; d0 = nd_even0,
      R0 = elladd(Eq, R0, R1); R1 = ellmul(Eq, R1, 2);
      d0 = nd_odd; d1 = nd_even1));
  my(t = -R0[1] / R0[2]);
  my(z = subst(Pol(ellformallog(E, 7)), 'x, t));
  my(sig0 = z + (1/6) * z^3);
  (2 / (mult + O(q^prec))^2) * log(d0 / sig0);
};

anom_reg_mod_p(q) = {
  my(a1 = geom_ha_anom(P1, q), a2 = geom_ha_anom(P2, q), a12 = geom_ha_anom(P12, q));
  my(ap12 = (a12 - a1 - a2) / 2);
  my(detA = a1 * a2 - ap12^2);
  my(v = valuation(detA, q));
  if(v > 0, return([v, 0]));
  my(r = truncate(detA + O(q)) % q);
  if(r < 0, r += q);
  [v, r];
};

print("=== Cross-checking O(log p) anomalous formula against PARI ellpadicregulator on all 8 anomalous primes <= 48,859 ===");
{
  my(chk_cnt = 0, chk_bad = 0);
  forprime(p = 5, 48859,
    if(p != 389 && ellap(E, p) == 1,
      my([v_fast, r_fast] = anom_reg_mod_p(p));
      my(reg_gp = ellpadicregulator(E, p, 6, [P1, P2]));
      my(r_gp = truncate(reg_gp + O(p)) % p);
      if(r_gp < 0, r_gp += p);
      chk_cnt++;
      if(v_fast != 0 || r_fast != r_gp, chk_bad++);
      printf("  #%d: p = %6d | fast Reg_p mod p = %6d | PARI Reg_p mod p = %6d | match = %d\n",
             chk_cnt, p, r_fast, r_gp, r_fast == r_gp)));
  printf("Cross-check summary: %d / %d exact matches (%d mismatches).\n\n", chk_cnt - chk_bad, chk_cnt, chk_bad);
}

print("=== Scanning ALL anomalous primes (a_p = 1, p != 389) in [5 .. 62,000,000] ===");
{
  my(tot = 0, deg_cnt = 0);
  forprime(p = 5, 62000000,
    if(p != 389 && ellap(E, p) == 1,
      tot++;
      my([v, r] = anom_reg_mod_p(p));
      if(v > 0 || r == 0,
        deg_cnt++;
        printf("  [EXCEPTIONAL ANOMALOUS!] #%3d: p = %8d | v_p(Reg_p) >= %d | Reg_p mod p = %d\n", tot, p, v, r),
        if(tot <= 12 || tot >= 185,
          printf("  #%3d: p = %8d | v_p(Reg_p) = %d | Reg_p mod p = %8d != 0\n", tot, p, v, r)))));
  printf("\nFINAL ANOMALOUS SCAN SUMMARY [5 .. 62,000,000]:\n");
  printf("  Total good ordinary anomalous primes (a_p = 1, p != 389): %d\n", tot);
  printf("  Primes with Reg_p == 0 (mod p) (v_p(Reg_p) >= 1): %d\n", deg_cnt);
}
quit;
