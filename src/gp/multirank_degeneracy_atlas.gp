/* ==========================================================================
   multirank_degeneracy_atlas.gp
   --------------------------------------------------------------------------
   Phase VII (v6.0.0) Track 1 Part B:
   1. Exports exact BigInt `[L_tam]P` and `[2*L_tam]P` pair coordinates
      (`results/logs/multirank_stdin.txt`) for `bin/multirank_reg_scan`:
        - 5077a1       (Rank 3, p <= 2,000,000)
        - 19 R3 census (Rank 3, 11197a1..25451a1, p <= 200,000)
        - 234446a1     (Rank 4, p <= 1,000,000)
        - 19047851a1   (Rank 5, p <= 500,000)
   2. Directly checks small odd good ordinary primes (`p = 3` and any `p | L_tam`)
      via `ellpadicregulator` so NO good ordinary prime is skipped by C++.
   ========================================================================== */

default(parisizemax, 1024000000);

OUT = "results/logs/multirank_stdin.txt";
FD = 0;

rat_uvd(P) = {
  if(P == [0], error("Unexpected point at infinity"));
  my(den = denominator(P[1]), d = sqrtint(den));
  if(d^2 != den, error(Str("Denominator not square: ", P)));
  my(u = P[1] * d^2, v = P[2] * d^3);
  if(denominator(u) != 1 || denominator(v) != 1, error(Str("Non-integer uv: ", P)));
  return([u, v, d]);
};

ltam_of(E) = {
  my(gr = ellglobalred(E), L = 1);
  for(k = 1, #gr[5], L = lcm(L, gr[5][k][4]));
  return(L);
};

emit_curve(lbl, E, pts, max_p) = {
  my(r = #pts, cond = ellglobalred(E)[1], Ltam = ltam_of(E),
     a1 = E.a1, a2 = E.a2, a3 = E.a3, a4 = E.a4, a6 = E.a6,
     disc = E.disc);
  filewrite(FD, Str(lbl, " ", r, " ", a1, " ", a2, " ", a3, " ", a4, " ", a6, " ", Ltam, " ", max_p, " ", disc));
  /* Check p = 3 and any p | Ltam directly in GP */
  my(small_ps = concat([3], factor(Ltam)[, 1]~));
  for(si = 1, #small_ps,
    my(sp = small_ps[si]);
    if(sp >= 3 && cond % sp != 0,
      my(ap = ellap(E, sp));
      if(ap != 0 && (sp + 1 - ap) % sp != 0,
        my(reg = ellpadicregulator(E, sp, 5, pts), v = valuation(reg, sp));
        if(v > r,
          printf("  [GP-SMALL] %s p=%d (ap=%d, Ltam=%d): DEGEN! v_p(Reg_p)=%d > r=%d, Reg=%Ps\n",
                 lbl, sp, ap, Ltam, v, r, reg);
        );
      );
    );
  );
  /* Diagonal i=1..r, then off-diagonal 1 <= i < j <= r */
  my(pairs = List());
  for(i = 1, r, listput(pairs, pts[i]));
  for(i = 1, r, for(j = i + 1, r, listput(pairs, elladd(E, pts[i], pts[j]))));
  for(k = 1, #pairs,
    my(Q = ellmul(E, pairs[k], Ltam), Q2 = ellmul(E, Q, 2),
       t1 = rat_uvd(Q), t2 = rat_uvd(Q2));
    filewrite(FD, Str(t1[1], " ", t1[2], " ", t1[3], " ", t2[1], " ", t2[2], " ", t2[3]));
  );
};

{
  FD = fileopen(OUT, "w");
  filewrite(FD, "# label rank a1 a2 a3 a4 a6 L_tam max_p disc");
  my(cnt3 = 0);
  forell(c, 5077, 26000,
    if(cnt3 < 20 && #c[3] == 3 && ellconvertname(c[1])[3] == 1,
      cnt3++;
      my(lbl = c[1], E = ellinit(c[2]), pts = c[3], mp = if(lbl == "5077a1", 2000000, 200000));
      emit_curve(lbl, E, pts, mp);
    );
  );
  if(cnt3 != 20, error("Expected 20 R3 curves"));

  my(E4 = ellinit([1, -1, 0, -79, 289]),
     pts4 = [[6, -1], [4, 3], [5, -2], [8, 7]]);
  emit_curve("234446a1", E4, pts4, 1000000);

  my(E5 = ellinit([0, 0, 1, -79, 342]),
     pts5 = [[-10, 11], [-8, 21], [-7, 23], [-6, 24], [-3, 23]]);
  emit_curve("19047851a1", E5, pts5, 500000);

  fileclose(FD);
  printf("Exported 22 higher-rank curves (20 R3 + R4 + R5) to %s!\n", OUT);
}
quit;
