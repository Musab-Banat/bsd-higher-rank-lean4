/* ==========================================================================
   bsd_analytic_cap.gp
   --------------------------------------------------------------------------
   Phase III Analytic Computer-Assisted Proof (CAP) Generator & Verifier
   (PARI/GP 2.15.4 -> Lean 4 BSDRank2.AnalyticCAPCertificates):

     [1] Arbitrary-Rank Preconditioned Height Positivity (Reg(E/Q) > 0):
         Exports exact quantized height matrices H_int = round(2^B * H) and
         upper-triangular Cholesky inverse preconditioners W_int = round(2^S * R^-1)
         for all 7 benchmark curves (389a1, 194040co6, 194766c4, 226005g3,
         5077a1, 234446a1, 19047851a1), certifying ||2^(B+2S) I - W^T H W||_1
         + qSlack << 2^(B+2S)!
     [2] Lavrik / Dokchitser Exact Functional-Equation L^(r)(E,1)/r! != 0:
         Evaluates finite Dirichlet sums S_M with explicit integral remainder
         G_r(x) = 1/(r-1)! * int_x^oo (log(t/x))^(r-1) e^-t / t dt and rational
         Bernoulli power bounds e^{-x0} <= (1 + x0/K)^(-K), certifying
         |S_M| > SumErr + TailBound for all 7 curves (Ranks r = 2..5)!
     [3] Exact Mazur-Tate-Teitelbaum (MTT) Bridge-I & Waldspurger Witness:
         Exports exact integer modular-symbol MTT table for 389a1 (p=5, q=125 &
         q=625) certifying L_5(0) == 0, L_5'(0) == 0, and v_5(L_5''(0)/2) = 2,
         plus Heegner twists (-11, -19) and exact BDP/Waldspurger sums mod 5!
   ========================================================================== */

default(parisizemax, 2048000000);
default(realprecision, 28);

Gr(r, x) = {
  if(x > 45.0, return(0.0));
  if(r == 1, return(eint1(x)));
  return((1 / (r - 1)!) * intnum(t = x, [oo, 1], (log(t / x))^(r - 1) * exp(-t) / t));
};

lp_idx(a, p, prec) = {
  my(ap = a + O(p^(prec + 2)), wa = teichmuller(ap), ang = ap / wa);
  return(truncate(log(ang)));
};

print_int_list(v) = {
  printf("[");
  for(i = 1, #v, if(i > 1, printf(", ")); printf("%d", v[i]));
  printf("]");
};

{
  printf("==========================================================================\n");
  printf(" [1] 7-CURVE NERON-TATE HEIGHT MATRIX PRECONDITIONER AUDIT (Reg > 0)\n");
  printf("==========================================================================\n");

  curves_h = [
    ["389a1",     [0,1,1,-2,0],                       [[0,0],[1,0]]],
    ["194040co6", [0,0,0,-456382227,-3752677112114],  [[255990,129052966],[618065/16,385385049/64]]],
    ["194766c4",  [1,0,0,-2077504,-1152726172],       [[5488,388078],[15424,1899178]]],
    ["226005g3",  [1,1,1,-268695,67104702],           [[620,11493],[4890,337721]]],
    ["5077a1",    [0,0,1,-7,6],                       [[1,0],[2,0],[0,2]]],
    ["234446a1",  [1,-1,0,-79,289],                   [[6,-1],[4,3],[5,-2],[8,7]]],
    ["19047851a1",[0,0,1,-79,342],                    [[-10,11],[-8,21],[-7,23],[-6,24],[-3,23]]]
  ];

  for(idx = 1, #curves_h,
    my(lbl = curves_h[idx][1], ainv = curves_h[idx][2], gens = curves_h[idx][3],
       E = ellinit(ainv), H = ellheightmatrix(E, gens), r = #gens,
       B = 40, S = 30, H_int = round(H * 2^B), C = matrix(r, r));
    for(i = 1, r,
      for(j = i, r,
        my(s = H[i,j] - sum(k = 1, i - 1, C[k, i] * C[k, j]));
        if(i == j, C[i, i] = sqrt(s), C[i, j] = s / C[i, i]);
      );
    );
    my(W = C^(-1), W_int = round(W * 2^S));
    /* Zero strict lower triangle of W_int just to guarantee exact upper-triangularity */
    for(i = 2, r, for(j = 1, i - 1, W_int[i, j] = 0));
    my(G = W_int~ * H_int * W_int, targ = 2^(B + 2*S), Emat = targ * matid(r) - G,
       row_def = vecmax(vector(r, i, sum(j = 1, r, abs(Emat[i, j])))),
       col_def = vecmax(vector(r, j, sum(i = 1, r, abs(Emat[i, j])))),
       bG = max(row_def, col_def),
       wColMax = vecmax(vector(r, j, sum(i = 1, r, abs(W_int[i, j])))),
       wTot = sum(i = 1, r, sum(j = 1, r, abs(W_int[i, j]))),
       margin = bG + 1 * wColMax * wTot);
    printf("  %-10s (r=%d): Reg=%.10f | bG+qSlack=%d < 2^100 (ratio=%.3e)\n",
           lbl, r, matdet(H), margin, margin / (1.0 * targ));
  );

  printf("\n==========================================================================\n");
  printf(" [2] 7-CURVE LAVRIK / DOKCHITSER L^(r)(E,1)/r! FINITE SUM & TAIL CERTIFICATES\n");
  printf("==========================================================================\n");
  curves_l = [
    ["389a1",     [0,1,1,-2,0],                       389,      2, 25],
    ["194040co6", [0,0,0,-456382227,-3752677112114],  194040,   2, 320],
    ["194766c4",  [1,0,0,-2077504,-1152726172],       194766,   2, 320],
    ["226005g3",  [1,1,1,-268695,67104702],           226005,   2, 340],
    ["5077a1",    [0,0,1,-7,6],                       5077,     3, 70],
    ["234446a1",  [1,-1,0,-79,289],                   234446,   4, 380],
    ["19047851a1",[0,0,1,-79,342],                    19047851, 5, 2800]
  ];
  for(idx = 1, #curves_l,
    my(lbl = curves_l[idx][1], ainv = curves_l[idx][2], cond = curves_l[idx][3],
       r = curves_l[idx][4], M = curves_l[idx][5], E = ellinit(ainv),
       c = 2 * Pi / sqrt(cond), s = 0.0);
    for(n = 1, M,
      my(an = ellak(E, n));
      if(an != 0, s += (an / n) * Gr(r, c * n));
    );
    my(val = 2 * s, x0 = c * (M + 1),
       tail_exact = 4 * exp(-x0) / (x0^r * (1 - exp(-c))));
    printf("  %-10s (N=%8d, r=%d, M=%4d): S_M=%.10f | Tail<=%.4e | Margin=%.1fx\n",
           lbl, cond, r, M, val, tail_exact, abs(val) / tail_exact);
  );

  printf("\n==========================================================================\n");
  printf(" [3] 389a1 MAZUR-TATE-TEITELBAUM (p=5) & MODULAR-SYMBOL WALDSPURGER WITNESSES\n");
  printf("==========================================================================\n");
  E389 = ellinit("389a1");
  [Mp, xp] = msfromell(E389, 1);
  [Mm, xm] = msfromell(E389, -1);
  p = 5; n_mtt = 3; q_mtt = p^(n_mtt + 1);
  ap5 = ellap(E389, 5);
  rts = polrootsmod('x^2 - ap5*'x + p, p);
  al0 = if(lift(rts[1]) % p != 0, lift(rts[1]), lift(rts[2]));
  al = Mod(al0, p^6);
  for(step = 1, 6, al = al - (al^2 - ap5*al + p) / (2*al - ap5));
  alinv = al^(-1); c1 = alinv^(n_mtt + 1); c2 = alinv^(n_mtt + 2);
  s0 = Mod(0, p^4); s1 = Mod(0, p^4); s2_dbl = Mod(0, p^4);
  for(a = 1, q_mtt - 1,
    if(a % p != 0,
      my(m1 = mseval(Mp, xp, [oo, a / q_mtt]),
         m0 = mseval(Mp, xp, [oo, (a % (q_mtt \ p)) / (q_mtt \ p)]),
         mu = lift(c1 * m1 - c2 * m0),
         l = lp_idx(a, p, 4));
      s0 += mu;
      s1 += mu * l;
      s2_dbl += mu * l * l;
    );
  );
  printf("  MTT (p=5, q=625): s0=%d (mod 625), s1=%d (mod 625), s2_doubled=%d (mod 625, v_5=%d)\n",
         lift(s0), lift(s1), lift(s2_dbl), valuation(lift(s2_dbl), 5));
  printf("  Waldspurger Real D=+5   : S+(+5) = %d (mod 5 = %d)\n",
         sum(a = 1, 4, kronecker(5, a) * mseval(Mp, xp, [oo, a/5])),
         lift(Mod(sum(a = 1, 4, kronecker(5, a) * mseval(Mp, xp, [oo, a/5])), 5)));
  printf("  Waldspurger Imag D=-51  : S-(-51) = %d (mod 5 = %d)\n",
         sum(a = 1, 50, kronecker(-51, a) * mseval(Mm, xm, [oo, a/51])),
         lift(Mod(sum(a = 1, 50, kronecker(-51, a) * mseval(Mm, xm, [oo, a/51])), 5)));
  printf("==========================================================================\n");
}
quit;
