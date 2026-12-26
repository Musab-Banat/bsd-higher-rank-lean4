\\ Independent High-Precision PARI/GP Track 2 Analytic CAP Audit (115 digits)
\\ Branch: ag1/bsd-nagell-lutz-formal-group (zero overlap with main / Waves 1-56)
\\ Covers all 7 flagship benchmark curves from cross_repo_breakthrough_plan.md
\\ using exact generator points from src/gp/bsd_analytic_cap.gp:
\\   389a1 (r=2), 5077a1 (r=3), 234446a1 (r=4), 19047851a1 (r=5),
\\   194040co6 (#Sha=4), 194766c4 (#Sha=4), 226005g3 (#Sha=4).
\\
\\ Proof Gate: لم أثبت المسألة — Numerical verification only; Strong BSD remains open.

default(realprecision, 115);

print("=== AG1 BSD TRACK 2 HIGH-PRECISION ANALYTIC CAP AUDIT (115 digits) ===");

ldlt_min_pivot(G) = {
  my(n = matsize(G)[1], L = matid(n), D = vector(n));
  for(i=1, n,
    my(s = G[i, i] - sum(k=1, i-1, L[i, k]^2 * D[k]));
    D[i] = s;
    for(j=i+1, n,
      L[j, i] = (G[j, i] - sum(k=1, i-1, L[j, k]*L[i, k]*D[k])) / D[i];
    );
  );
  vecmin(D);
};

audit_curve(label, ainvs, gens, do_L) = {
  my(E = ellinit(ainvs));
  my(r = #gens);
  my(G = ellheightmatrix(E, gens));
  my(dmin = ldlt_min_pivot(G));
  my(reg = matdet(G));
  my(ginfo = ellglobalred(E));
  my(cond = ginfo[1], tam = ginfo[3]);
  my(tors = elltors(E)[1]);
  my(om = E.omega[1] * if(E.disc > 0, 2, 1));
  my(Lf, Lr, sha);
  printf("CURVE=%-11s N=%-9d r=%d tors=%d tam=%-3d Omega=%.12g Reg=%.14g LDLT_min=%.12g",
         label, cond, r, tors, tam, om, reg, dmin);
  if(do_L,
    Lf = lfuncreate(E);
    Lr = lfun(Lf, 1, r) / r!;
    sha = Lr * tors^2 / (om * reg * tam);
    printf(" L^(r)/r!=%.14g sha_est=%.14g\n", Lr, sha);
  ,
    printf(" (L-deriv skipped: N>500k)\n");
  );
};

audit_curve("389a1",      [0, 1, 1, -2, 0],                             [[0,0], [-1,1]], 1);
audit_curve("5077a1",     [0, 0, 1, -7, 6],                             [[1,0], [2,0], [0,2]], 1);
audit_curve("234446a1",   [1, -1, 0, -79, 289],                         [[6,-1], [4,3], [5,-2], [8,7]], 1);
audit_curve("19047851a1", [0, 0, 1, -79, 342],                          [[-10,11], [-8,21], [-7,23], [-6,24], [-3,23]], 0);
audit_curve("194040co6",  [0, 0, 0, -456382227, -3752677112114],        [[255990,129052966], [618065/16,385385049/64]], 1);
audit_curve("194766c4",   [1, 0, 0, -2077504, -1152726172],             [[5488,388078], [15424,1899178]], 1);
audit_curve("226005g3",   [1, 1, 1, -268695, 67104702],                 [[620,11493], [4890,337721]], 1);

print("\n=== 389a1 BDP / Auxiliary Imaginary Quadratic Fields & p-adic L (MTT) ===");
{
  my(E389 = ellinit([0, 1, 1, -2, 0]));
  my(ps = [5, 7, 11]);
  for(i=1, #ps,
    my(p = ps[i]);
    my(pr = if(p == 11, 3, 4));
    my(Lp0 = ellpadicL(E389, p, pr, 0));
    my(Lp2 = ellpadicL(E389, p, pr, 2));
    printf("p=%-2d ap=%-3d Lp(0)=%Ps Lp''(0)/2=%Ps\n", p, ellap(E389, p), Lp0, Lp2);
  );
  my(ds = [7, 11, 19]);
  for(i=1, #ds,
    my(d = ds[i]);
    my(Et = ellinit(elltwist(E389, -d)));
    printf("K=Q(sqrt(-%d)) [SPLIT chi_K(389)=%+d]: N=%d rootno=%d L'(E^K,1)=%.12g | chi_K(5,7,11)=(%d,%d,%d)\n",
           d, kronecker(-d, 389), ellglobalred(Et)[1], ellrootno(Et), lfun(Et, 1, 1),
           kronecker(-d, 5), kronecker(-d, 7), kronecker(-d, 11));
  );
  my(ws = [-3, -8, -43]);
  for(i=1, #ws,
    my(D = ws[i]);
    my(Et = ellinit(elltwist(E389, D)));
    printf("WALD_TWIST D=%d: N=%d rootno=%d L(E^D,1)=%.12g\n",
           D, ellglobalred(Et)[1], ellrootno(Et), lfun(Et, 1));
  );
}

print("\n=== EXACT SILVERMAN VIII.4 TWO-SIDED HEIGHT CHECK ON ALL 7 CURVES ===");
{
  my(curves = [
    ["389a1",      [0, 1, 1, -2, 0],                             [0, 0]],
    ["5077a1",     [0, 0, 1, -7, 6],                             [1, 0]],
    ["234446a1",   [1, -1, 0, -79, 289],                         [6, -1]],
    ["19047851a1", [0, 0, 1, -79, 342],                          [-10, 11]],
    ["194040co6",  [0, 0, 0, -456382227, -3752677112114],        [255990, 129052966]],
    ["194766c4",   [1, 0, 0, -2077504, -1152726172],             [5488, 388078]],
    ["226005g3",   [1, 1, 1, -268695, 67104702],                 [620, 11493]]
  ]);
  for(i=1, #curves,
    my(lbl = curves[i][1], a = curves[i][2], P = curves[i][3]);
    my(E = ellinit(a));
    my(b2 = E.b2, b4 = E.b4, b6 = E.b6, b8 = E.b8, disc = E.disc);
    my(X = numerator(P[1]), Z = denominator(P[1]));
    my(phi2 = X^4 - b4*X^2*Z^2 - 2*b6*X*Z^3 - b8*Z^4);
    my(fw   = 4*X^3*Z + b2*X^2*Z^2 + 2*b4*X*Z^3 + b6*Z^4);
    my(g = gcd(phi2, fw));
    my(M = max(abs(X), abs(Z)), M2 = max(abs(phi2)/g, abs(fw)/g));
    my(Cup = max(1 + abs(b4) + 2*abs(b6) + abs(b8), 4 + abs(b2) + 2*abs(b4) + abs(b6)));
    my(u0 = disc, u1 = 4*b2*b4*b8 - 4*b6*b8 - 4*b2*b6^2, u2 = -4*b8^2 + 11*b4^2*b8 - 11*b4*b6^2, u3 = 6*b4*b6*b8 - 6*b6^3);
    my(v0 = -b2*b4*b8 + b6*b8 + b2*b6^2, v1 = -4*b8^2 + 4*b4^2*b8 - 4*b4*b6^2, v2 = -b2*b8^2 + 13*b4*b6*b8 - 12*b6^3, v3 = 6*b4*b8^2 - 6*b6^2*b8);
    my(Cx = abs(u0)+abs(u1)+abs(u2)+abs(u3)+abs(v0)+abs(v1)+abs(v2)+abs(v3));
    my(Cz = 48+8*abs(b2)+abs(b2^2-32*b4)+12+abs(b2)+10*abs(b4)+abs(b2*b4-27*b6));
    my(Clow = max(Cx, Cz));
    my(ok = (disc % g == 0) && (M^4 <= Clow * M2) && (M2 <= Cup * M^4));
    printf("HEIGHT %-11s g=%-6d g|D=%d M=%-7d M2=%-20d ok=%d\n", lbl, g, (disc % g == 0), M, M2, ok);
  );
}
print("=== DONE ===");
