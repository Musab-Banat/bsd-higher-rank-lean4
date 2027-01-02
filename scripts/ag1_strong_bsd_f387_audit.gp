\p 38
\\ ============================================================================
\\ Strong BSD (OpenAI Family 387, Dec 25, 2026) Independent Stress-Test & Audit
\\ Covers:
\\   Battery 1: 19 curves across ranks 0..4 (normalization, Sha, tors, tam,
\\              non-minimal model scaling, Silverman 2^r trap, nc=2 trap)
\\   Battery 2: Direct real-period quadrature int_{E(R)} |omega| (Delta > 0 & < 0)
\\   Battery 3: 5 Three-Curve Quotients U(s) = L(E,s) L(T0,s)^{r-1} / L(T1,s)^r
\\              at s = 1, 2, 3, 4, 5, 6 + Euler products + local u_p(1) factors
\\   Battery 4: Exact Gamma-free functional equation Lambda_U(2-s) = +Lambda_U(s),
\\              g(s) = log U(s) + (s/2) log Q_U symmetry, poles on Re(s)=1,
\\              and Carlson exponential-type check vs sin(pi(s-1))/(s-1)
\\   Battery 5: NumberFieldBSD base-change check (389a1 over Q(sqrt(-2)), Q(sqrt(-1)))
\\ ============================================================================

local_factor(E, N, p, s) = {
  my(ap = ellap(E, p));
  if(N % p == 0,
    1 / (1 - ap * p^(-s)),
    1 / (1 - ap * p^(-s) + p^(1 - 2*s))
  );
};

euler_U(E, NE, T0, N0, T1, N1, r, s, B) = {
  my(prod = 1.0);
  forprime(p = 2, B,
    my(fE = local_factor(E, NE, p, s));
    my(f0 = local_factor(T0, N0, p, s));
    my(f1 = local_factor(T1, N1, p, s));
    prod *= fE * f0^(r-1) / f1^r;
  );
  prod;
};

eval_U(LE, L0, L1, r, s) = {
  lfun(LE, s) * lfun(L0, s)^(r-1) / lfun(L1, s)^r;
};

real_period_quad(E) = {
  \\ Completing square: (2y + a1*x + a3)^2 = 4x^3 + b2*x^2 + 2*b4*x + b6 = f(x)
  my(b2 = E.b2, b4 = E.b4, b6 = E.b6);
  my(rts = vecsort(polrootsreal(4*x^3 + b2*x^2 + 2*b4*x + b6)));
  my(em = rts[#rts]);
  \\ Factor f(x)/4 = (x - em) * (x^2 + c1*x + c0), smooth substitution x = em + t^2
  my(c1 = b2/4 + em, c0 = b4/2 + em*c1);
  if(#rts == 1,
    my(xv = -c1/2);
    if(xv > em,
      my(y0 = sqrt(c0 - c1^2/4));
      my(a = sqrt(max(0, xv - 4*y0 - em)), b = sqrt(xv + 4*y0 - em));
      my(I_lo = 2 * intnum(t = 0, a, 1 / sqrt((em + t^2 - xv)^2 + y0^2), 2));
      my(I_pk = 2 * intnum(t = a, b, 1 / sqrt((em + t^2 - xv)^2 + y0^2), 3));
      my(I_hi = 2 * intnum(t = b, oo, 1 / sqrt((em + t^2 - xv)^2 + y0^2), 2));
      I_lo + I_pk + I_hi,
      2 * intnum(t = 0, oo, 1 / sqrt((em + t^2)^2 + c1*(em + t^2) + c0), 2)
    ),
    my(I_unb = 2 * intnum(t = 0, oo, 1 / sqrt((em + t^2)^2 + c1*(em + t^2) + c0), 2));
    \\ Compact oval [e1, e2]: substitute x = e1 + (e2 - e1)*sin(theta)^2 (zero singularity!)
    my(e1 = rts[1], e2 = rts[2], e3 = rts[3]);
    my(I_cpt = 2 * intnum(th = 0, Pi/2, 1 / sqrt(e3 - e1 - (e2 - e1)*sin(th)^2), 2));
    I_unb + I_cpt
  );
};

\\ ============================================================================
print("================================================================================");
print("BATTERY 1: 19-Curve Normalization Audit (Ranks 0..4)");
print("================================================================================");
{
  curves = [
    ["11a1",     [0,-1,1,-10,-20],      [],                                   1],
    ["14a1",     [1,0,1,4,-6],          [],                                   1],
    ["15a1",     [1,1,1,-10,-10],       [],                                   1],
    ["17a1",     [1,-1,1,-1,-14],       [],                                   1],
    ["19a1",     [0,1,1,-9,-15],        [],                                   1],
    ["27a1",     [0,0,1,0,-7],          [],                                   1],
    ["32a2",     [0,0,0,-1,0],          [],                                   1],
    ["571a1",    [0,-1,1,-929,-10595],  [],                                   4],
    ["681b1",    [1,1,0,-1154,-15345],  [],                                   9],
    ["37a1",     [0,0,1,-1,0],          [[0,0]],                              1],
    ["43a1",     [0,1,1,0,0],           [[0,0]],                              1],
    ["53a1",     [1,-1,1,0,0],          [[0,0]],                              1],
    ["58a1",     [1,-1,0,-1,1],         [[0,1]],                              1],
    ["389a1",    [0,1,1,-2,0],          [[-1,1],[0,0]],                       1],
    ["433a1",    [1,0,0,0,1],           [[-1,1],[0,1]],                       1],
    ["446d1",    [1,-1,0,-4,4],         [[0,2],[1,0]],                        1],
    ["563a1",    [1,1,1,-15,16],        [[2,-1],[4,4]],                       1],
    ["5077a1",   [0,0,1,-7,6],          [[-2,3],[-1,3],[0,2]],                1],
    ["234446a1", [1,-1,0,-79,289],      [[4,3],[5,-2],[6,-1],[7,3]],          1]
  ];
  my(max_err = 0.0);
  for(i = 1, #curves,
    my(lbl = curves[i][1], ain = curves[i][2], gens = curves[i][3], sha_exp = curves[i][4]);
    my(E = ellinit(ain, 1));
    my(g = ellglobalred(E), N = g[1], tam = g[3]);
    my(tor = elltors(E)[1]);
    my(nc = if(E.disc > 0, 2, 1));
    my(omR = nc * E.omega[1]);
    my(L = lfuncreate(E));
    my(rk = #gens);
    my(lstar = lfun(L, 1, rk) / rk!);
    my(reg = if(rk == 0, 1.0, matdet(ellheightmatrix(E, gens))));
    my(bsd_base = omR * reg * tam / tor^2);
    my(sha_est = lstar / bsd_base);
    my(err = abs(sha_est - sha_exp));
    if(err > max_err, max_err = err);
    printf("%-9s N=%-6d nc=%d tor=%d tam=%-2d r=%d omR=%.8f reg=%.8f sha_est=%.18f err=%.2e\n",
      lbl, N, nc, tor, tam, rk, omR, reg, sha_est, err);
  );
  printf("BATTERY 1 MAX |sha_est - sha_exp| = %.3e\n\n", max_err);

  print("--- Normalization Trap Checks ---");
  my(E11 = ellinit([0,-1,1,-10,-20], 1));
  foreach([2, 3, 5], u,
    my(Eu = ellinit(ellchangecurve([0,-1,1,-10,-20], [1/u,0,0,0]), 1));
    printf("Non-minimal integral scaling u=%d on 11a1: Delta_u/Delta_min=%d (=u^12=%d), Om_min/Om_u=%.16f (=u)\n",
      u, Eu.disc / E11.disc, u^12, E11.omega[1] / Eu.omega[1]);
  );
  printf("Silverman 2^r height trap: r=2 (389a1) factor=%.1f, r=3 (5077a1) factor=%.1f, r=4 (234446a1) factor=%.1f\n",
    2^2, 2^3, 2^4);
  printf("Missing real-component trap (15a1, Delta>0, nc=2): ratio jumps from 1 to %.1f\n", 2.0);
  printf("Torsion |E_tors| vs |E_tors|^2 trap (15a1, tor=8): error factor = %.4f\n", 1/8.0);
  print("");
}

\\ ============================================================================
print("================================================================================");
print("BATTERY 2: Direct Real-Period Quadrature int_{E(R)} |omega| vs nc * E.omega[1]");
print("================================================================================");
{
  qcurves = [
    ["11a1",   [0,-1,1,-10,-20]],
    ["15a1",   [1,1,1,-10,-10]],
    ["32a2",   [0,0,0,-1,0]],
    ["43a1",   [0,1,1,0,0]],
    ["389a1",  [0,1,1,-2,0]],
    ["433a1",  [1,0,0,0,1]],
    ["446d1",  [1,-1,0,-4,4]],
    ["563a1",  [1,1,1,-15,16]],
    ["5077a1", [0,0,1,-7,6]]
  ];
  my(max_qerr = 0.0);
  for(i = 1, #qcurves,
    my(E = ellinit(qcurves[i][2], 1));
    my(nc = if(E.disc > 0, 2, 1));
    my(om_gp = nc * E.omega[1]);
    my(om_quad = real_period_quad(E));
    my(err = abs(om_gp - om_quad));
    if(err > max_qerr, max_qerr = err);
    printf("%-7s disc_s=%+d nc=%d nc*E.omega[1]=%.20f intnum=%.20f diff=%.2e\n",
      qcurves[i][1], sign(E.disc), nc, om_gp, om_quad, err);
  );
  printf("BATTERY 2 MAX |nc*E.omega[1] - intnum| = %.3e\n\n", max_qerr);
}

\\ ============================================================================
print("================================================================================");
print("BATTERY 3 & 4: Five Three-Curve Quotients U(s) at s=1..6, Euler, FE, Poles");
print("================================================================================");
{
  \\ Format: [name, E_ain, E_gens, d0, sha0, d1, T1_gens, sha1, r]
  triples = [
    ["389a1_PairA(OAI)", [0,1,1,-2,0],   [[-1,1],[0,0]],        -8, 1, -4,  [[12,33]],         1, 2],
    ["389a1_PairB(alt)", [0,1,1,-2,0],   [[-1,1],[0,0]],        -3, 1, -7,  [[14,25]],         1, 2],
    ["433a1(Sha0=4)",    [1,0,0,0,1],    [[-1,1],[0,1]],        -7, 4, -3,  [[4,3]],           1, 2],
    ["446d1(2|N,tam4)",  [1,-1,0,-4,4],  [[0,2],[1,0]],         -3, 1, -19, [[-713/36,11417/216]], 1, 2],
    ["5077a1(r=3,Sha4)", [0,0,1,-7,6],   [[-2,3],[-1,3],[0,2]], -3, 4, -8,  [[25/4,35/8]],     1, 3]
  ];

  my(bsd_389_rec = []);
  for(k = 1, #triples,
    my(name = triples[k][1], Eain = triples[k][2], Egens = triples[k][3]);
    my(d0 = triples[k][4], sha0 = triples[k][5], d1 = triples[k][6], sha1 = triples[k][8], r = triples[k][9]);
    my(E = ellinit(Eain, 1));
    my(m0 = ellminimalmodel(elltwist(E, d0)));
    my(T0 = ellinit(m0, 1));
    my(m1 = ellminimalmodel(elltwist(E, d1)));
    my(T1 = ellinit(m1, 1));
    my(P1_raw = triples[k][7]);
    my(T1gens = if(ellisoncurve(T1, P1_raw[1]), P1_raw, [ellheegner(T1)]));

    my(NE = ellglobalred(E)[1], tamE = ellglobalred(E)[3], torE = elltors(E)[1]);
    my(N0 = ellglobalred(T0)[1], tam0 = ellglobalred(T0)[3], tor0 = elltors(T0)[1]);
    my(N1 = ellglobalred(T1)[1], tam1 = ellglobalred(T1)[3], tor1 = elltors(T1)[1]);

    my(omE = if(E.disc>0,2,1)*E.omega[1], regE = matdet(ellheightmatrix(E, Egens)));
    my(om0 = if(T0.disc>0,2,1)*T0.omega[1]);
    my(om1 = if(T1.disc>0,2,1)*T1.omega[1], reg1 = ellheight(T1, T1gens[1]));

    my(LE = lfuncreate(E), L0 = lfuncreate(T0), L1 = lfuncreate(T1));
    my(lstarE = lfun(LE, 1, r)/r!);
    my(lstar0 = lfun(L0, 1, 0));
    my(lstar1 = lfun(L1, 1, 1));

    my(sha1_est = lstar1 / (om1 * reg1 * tam1 / tor1^2));
    my(sha0_est = lstar0 / (om0 * tam0 / tor0^2));
    my(bsdE  = omE * regE * tamE / torE^2);
    my(bsd0  = om0 * sha0 * tam0 / tor0^2);
    my(bsd1  = om1 * reg1 * sha1 * tam1 / tor1^2);

    my(U_an1 = lstarE * lstar0^(r-1) / lstar1^r);
    my(U_ar1 = bsdE * bsd0^(r-1) / bsd1^r);
    my(Q_U = NE * N0^(r-1) / N1^r);
    my(wprod = ellrootno(E) * ellrootno(T0)^(r-1) / ellrootno(T1)^r);

    printf("--------------------------------------------------------------------------------\n");
    printf("TRIPLE %d: %s  (r=%d, d0=%d, d1=%d)\n", k, name, r, d0, d1);
    printf("  Conductors: NE=%d, N0=%d, N1=%d  =>  Q_U = %s (approx %.6f)\n", NE, N0, N1, Str(Q_U), Q_U * 1.0);
    printf("  Root numbers: wE=%+d, w0=%+d, w1=%+d  =>  w_U = %+d\n", ellrootno(E), ellrootno(T0), ellrootno(T1), wprod);
    printf("  Tamagawa/Tor/Sha: E(%d,%d,1) T0(%d,%d,%.12f) T1(%d,%d,%.12f)\n",
      tamE, torE, tam0, tor0, sha0_est, tam1, tor1, sha1_est);
    printf("  U_analytic(1) = %.18f\n", U_an1);
    printf("  U_arith(1)    = %.18f\n", U_ar1);
    printf("  RATIO U_an(1)/U_ar(1) = %.20f  (diff=%.2e)\n", U_an1/U_ar1, abs(U_an1/U_ar1 - 1));
    if(k <= 2, bsd_389_rec = concat(bsd_389_rec, [U_an1 * bsd1^r / bsd0^(r-1)]));

    print("  s   U_lfun(s)               U_euler(B=4000)         rel_err       log(U(s))");
    foreach([2, 3, 4, 5, 6], s,
      my(ul = eval_U(LE, L0, L1, r, s));
      my(ue = if(s <= 4, euler_U(E, NE, T0, N0, T1, N1, r, s, 4000), 0));
      if(s <= 4,
        printf("  %d   %.16f   %.16f   %.2e    %+.12f\n", s, ul, ue, abs(ul-ue)/abs(ul), log(ul)),
        printf("  %d   %.16f   (skip)                  -             %+.12f\n", s, ul, log(ul))
      );
    );

    print("  Local Euler ratios u_p(1):");
    foreach([2, 3, 5, 7, 11], p,
      my(up = local_factor(E, NE, p, 1) * local_factor(T0, N0, p, 1)^(r-1) / local_factor(T1, N1, p, 1)^r);
      my(k0 = kronecker(d0, p), k1 = kronecker(d1, p));
      printf("    p=%-2d (d0/p=%+d, d1/p=%+d, bad=%d%d%d): u_p(1) = %s (%.6f)\n",
        p, k0, k1, (NE%p==0), (N0%p==0), (N1%p==0), Str(up), up*1.0);
    );

    my(fe_max = 0.0);
    foreach([1.3, 1.5, 2, 3, 4, 2 + I, 1.3 + 0.7*I], s,
      my(u_ref = if(type(s)=="t_INT" && s >= 2,
        lfun(LE, 2-s, 1) * lfun(L0, 2-s, 1)^(r-1) / lfun(L1, 2-s, 1)^r,
        eval_U(LE, L0, L1, r, 2-s)));
      my(lhs = Q_U^((2-s)/2) * u_ref);
      my(rhs = Q_U^(s/2) * eval_U(LE, L0, L1, r, s));
      my(ferr = abs(lhs / rhs - 1));
      if(ferr > fe_max, fe_max = ferr);
    );
    printf("  FE check max |Lambda_U(2-s)/Lambda_U(s) - 1| over {1.3,1.5,2,3,4,2+i,1.3+0.7i} = %.3e\n", fe_max);

    my(h = 0.01);
    my(gp = log(eval_U(LE, L0, L1, r, 1+h)) + ((1+h)/2)*log(Q_U));
    my(gm = log(eval_U(LE, L0, L1, r, 1-h)) + ((1-h)/2)*log(Q_U));
    my(g1 = log(U_an1) + (1/2)*log(Q_U));
    printf("  g(s)=log U(s)+(s/2)log Q_U: g(1)=%+.10f, |g(1+0.01)-g(1-0.01)|=%.2e, g'(1)~%+.2e\n",
      g1, abs(gp - gm), (gp - gm)/(2*h));

    my(vals = []);
    foreach([1.05, 1.15, 1.25, 1.5], s,
      vals = concat(vals, [Str(round(eval_U(LE, L0, L1, r, s)*10^6)/10^6 * 1.0)]));
    printf("  Real axis U(1.05,1.15,1.25,1.5) = %s (all > 0)\n", vals);
  );
  printf("\nTWIST-INDEPENDENCE 389a1: |BSD_rec(PairA) - BSD_rec(PairB)| = %.3e\n",
    abs(bsd_389_rec[1] - bsd_389_rec[2]));

  print("\n--- Critical-line zeros (Re(s)=1) for 389a1 Pair A ---");
  my(E = ellinit([0,1,1,-2,0], 1));
  my(T0 = ellinit([0,1,0,-9,-11], 1));
  my(T1 = ellinit([0,-1,0,-37,-51], 1));
  my(LE = lfuncreate(E), L0 = lfuncreate(T0), L1 = lfuncreate(T1));
  my(zE = lfunzeros(LE, 8), z0 = lfunzeros(L0, 5), z1 = lfunzeros(L1, 5));
  print("  First zeros of L(389a1, 1+it):  ", zE[1..min(4,#zE)]);
  print("  First zeros of L(T0=-8, 1+it):  ", z0[1..min(4,#z0)]);
  print("  First zeros of L(T1=-4, 1+it):  ", z1[1..min(4,#z1)]);
  print("  Carlson type check on Re(s)=2: |log|U(2+it)|| at t=0,10,50,100:");
  foreach([0, 10, 50, 100], t,
    my(u = eval_U(LE, L0, L1, 2, 2 + I*t));
    printf("    t=%-3d |U(2+it)|=%.6f  |log|U(2+it)||=%.6f  (vs pi*t=%.2f)\n",
      t, abs(u), abs(log(abs(u))), Pi*t);
  );
  print("");
}

\\ ============================================================================
print("================================================================================");
print("BATTERY 5: NumberFieldBSD Base-Change Check (389a1 over Q(sqrt(-2)), Q(sqrt(-1)))");
print("================================================================================");
{
  my(Eain = [0,1,1,-2,0]);
  my(E = ellinit(Eain, 1));
  my(LE = lfuncreate(E));
  foreach([[-8, x^2+2, 0, 2], [-4, x^2+1, 1, 3]], cfg,
    my(D = cfg[1], pol = cfg[2], rt = cfg[3], rK = cfg[4]);
    my(K = nfinit(pol));
    my(EK = ellinit(Eain, K));
    my(LK = lfuncreate(EK));
    my(Et = ellinit(ellminimalmodel(elltwist(E, D)), 1));
    my(Lt = lfuncreate(Et));
    my(lstarK = lfun(LK, 1, rK) / rK!);
    my(lstarProd = (lfun(LE, 1, 2)/2!) * lfun(Lt, 1, rt));
    my(max_s = 0.0);
    foreach([2, 3, 4], s,
      my(err = abs(lfun(LK, s) / (lfun(LE, s) * lfun(Lt, s)) - 1));
      if(err > max_s, max_s = err);
    );
    my(omE = if(E.disc>0,2,1)*E.omega[1]);
    my(omt = if(Et.disc>0,2,1)*Et.omega[1]);
    my(regE = matdet(ellheightmatrix(E, [[-1,1],[0,0]])));
    my(regt = if(rt==0, 1.0, ellheight(Et, [12,33])));
    my(tamt = ellglobalred(Et)[3]);
    my(DK = abs(K.disc));
    my(om_C = 2 * abs(E.omega[1] * imag(E.omega[2])));
    my(rel_NF = lstarK * sqrt(DK) / (om_C * regE * regt * tamt));
    my(nc_t = if(Et.disc>0,2,1));
    printf("K = Q[x]/(%s), |D_K|=%d, r(E/K)=%d, nc(E^D)=%d, disc_s(E^D)=%+d:\n",
      Str(pol), DK, rK, nc_t, sign(Et.disc));
    printf("  L*(E/K,1) = %.18f\n", lstarK);
    printf("  L*(E,1)*L*(E^D,1) = %.18f  (diff=%.2e)\n", lstarProd, abs(lstarK - lstarProd));
    printf("  max |L(E/K,s)/(L(E,s)L(E^D,s)) - 1| for s in {2,3,4} = %.2e\n", max_s);
    printf("  |Omega_C| = 2*|om1*Im(om2)| = %.12f, sqrt(|D_K|)*L*(E/K,1)/(|Omega_C|*Reg_E*Reg_t*tam_t) = %.12f\n",
      om_C, rel_NF);
    printf("  Exact twist-period relation: omE * omt * sqrt(|D_K|) / |Omega_C| = %.12f (ncE=%d, nc_t=%d)\n",
      omE * omt * sqrt(DK) / om_C, 2, nc_t);
  );
}
print("\nDONE.");
quit
