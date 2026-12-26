/* ============================================================================
 * ag1_bsd_heegner_and_reg_atlas.gp
 * ============================================================================
 * Wave B (Section 3.1 of `bsd_rank2_complete_study.md`):
 *   Exact 50-digit verification of Base Heegner Point Collapse (y_K = O_E)
 *   AND Kolyvagin Ring-Class Revival (y_{l,inf} != O_E) across:
 *     - 389a1 with K_2 = Q(sqrt(-19))  (completing K_1=-11, K_2=-19!)
 *     - 643a1 with K_1 = Q(sqrt(-11)) and K_2 = Q(sqrt(-19))
 *     - 709a1 with K_1 = Q(sqrt(-11)) and K_2 = Q(sqrt(-19))
 *   (Uses exact quadratic root B_0 mod 2N with B_0^2 = D mod 4N and matches
 *    Phi_E(tau_1) to the nearest exact integer lattice point in Z*Om1 + Z*Om2!)
 *
 * Wave C (Section 3.3 & 6.2 of `bsd_rank2_complete_study.md`):
 *   Bridge I Normalized p-adic Regulator Unit Sweep (5 <= p <= 200) across
 *   ALL 14 benchmark curves: 12 Rank-2 (`389a1..1483a1`), Rank-3 (`5077a1`),
 *   and Rank-4 (`234446a1`)! Records every supersingular prime, anomalous prime,
 *   and every rare non-unit regulator prime (v_p(Reg_p) > r).
 *
 * Proof Gate: لم أثبت المسألة — Numerical verification only.
 * ============================================================================ */

default(parisizemax, 1024000000);
default(realprecision, 55);

print("=== WAVE B: MULTI-CURVE HEEGNER BASE COLLAPSE & KOLYVAGIN RING-CLASS REVIVAL ===");
{
  my(jobs = [
    ["389a1", -19],
    ["643a1", -11], ["643a1", -19],
    ["709a1", -11], ["709a1", -19]
  ]);
  foreach(jobs, jb,
    my(lbl = jb[1], D = jb[2], E = ellinit(lbl), N = ellglobalred(E)[1]);
    my(Om1 = E.omega[1], Om2 = E.omega[2], an = ellan(E, 14000));
    my(Phi = (tau) -> my(q = exp(2*Pi*I*tau), s = 0, qn = q);
      for(n = 1, #an, s += (an[n]/n)*qn; qn *= q; if(abs(qn) < 1e-56, break)); s);
    /* Find B0 with B0^2 = D mod 4N (0 < B0 < 2N) */
    my(rN = lift(sqrt(Mod(D, N))));
    my(B0 = if((rN - D)%2 == 0, rN, N - rN));
    if((B0^2 - D) % (4*N) != 0, B0 = 2*N - B0);
    if((B0^2 - D) % (4*N) != 0, printf("SKIP %s D=%d (no B0)\n", lbl, D); next);
    my(tau1 = (-B0 + I*sqrt(-D)) / (2*N));
    my(z1 = Phi(tau1));
    /* Nearest integer lattice combination m1*Om1 + m2*Om2 (real Om1, purely imag/half-period Om2) */
    my(m2 = round(imag(z1) / imag(Om2)));
    my(m1 = round(real(z1 - m2*Om2) / real(Om1)));
    my(lat_err = abs(z1 - (m1*Om1 + m2*Om2)));
    my(w_sign = ellrootno(E), hK = qfbclassno(D));
    printf("HEEG %-6s N=%-3d D=%-3d h=%d B0=%-4d | nearest=(%d,%d) | |z1-L|=%.2e | ",
      lbl, N, D, hK, B0, m1, m2, lat_err);
    /* Find two smallest inert Kolyvagin primes l > 10 with l !| N */
    my(lcnt = 0);
    forprime(l = 11, 60,
      if(lcnt >= 2, break);
      if(N % l == 0 || kronecker(D, l) != -1, next);
      my(zl = Phi(l * tau1), pl = ellztopoint(E, zl));
      printf("l=%d(|x|=%.4f) ", l, if(pl==[0], 0.0, abs(pl[1])));
      lcnt++;
    );
    printf("\n");
  );
}

default(realprecision, 28);
print("\n=== WAVE C: BRIDGE I REGULATOR UNIT SWEEP (5 <= p <= 200) ACROSS ALL 14 CURVES ===");
{
  my(curves = [
    ["389a1", 2], ["433a1", 2], ["446d1", 2], ["563a1", 2], ["571b1", 2],
    ["643a1", 2], ["655a1", 2], ["664a1", 2], ["681c1", 2], ["707a1", 2],
    ["709a1", 2], ["1483a1", 2], ["5077a1", 3], ["234446a1", 4]
  ]);
  foreach(curves, item,
    my(lbl = item[1], rk = item[2], E = ellinit(lbl), g = ellgenerators(E));
    my(ord_cnt = 0, ss_list = List(), anom_list = List(), nonunit = List());
    forprime(p = 5, 200,
      if(E.disc % p == 0, next);
      my(ap = ellap(E, p));
      if(ap % p == 0,
        listput(ss_list, p),
        ord_cnt++;
        if(Mod(ap, p) == 1, listput(anom_list, p));
        my(reg = ellpadicregulator(E, p, 3, g));
        my(v_exc = valuation(reg, p) - rk);
        if(v_exc != 0, listput(nonunit, [p, v_exc]));
      );
    );
    printf("REG %-8s r=%d ord=%-2d unit=%-2d/%-2d | nonunit=%-20Ps | ss=%-14Ps | anom=%Ps\n",
      lbl, rk, ord_cnt, ord_cnt - #nonunit, ord_cnt, Vec(nonunit), Vec(ss_list), Vec(anom_list));
  );
}
print("=== DONE ===");
quit;
