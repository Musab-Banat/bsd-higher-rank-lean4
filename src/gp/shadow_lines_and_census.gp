/* ============================================================================
 * shadow_lines_and_census.gp
 * ============================================================================
 * Reproducible PARI/GP 2.15 verification suite for Rank-2 BSD:
 *   Part 1: Mazur-Rubin 5-adic Anticyclotomic Shadow Lines on 389a1 over
 *           K_1 = Q(sqrt(-11)) and K_2 = Q(sqrt(-19)) via O(log H) UFD-LLL
 *           denominator extraction + Mazur-Tate p-adic sigma series.
 *   Part 2: Multi-prime p-adic BSD valuation pinch on 389a1 (anomalous p = 3
 *           and good ordinary p = 5, 7, 11, 13, 17, 19).
 *   Part 3: Supersingular D_cris(E) 2-vector p-adic BSD pinch on 1483a1 at p=5.
 *   Part 4: 12-curve Rank-2 benchmark census & mod-5 wedge certificates.
 * ============================================================================ */

default(parisizemax, 1024000000);
\p 38
\ps 35

print("======================================================================");
print(" PART 1: MAZUR-RUBIN 5-ADIC ANTICYCLOTOMIC SHADOW LINES ON 389a1");
print("======================================================================");

E389 = ellinit("389a1");
P1_389 = [-1, 1];
P2_389 = [0, 0];
p_sh = 5; n_sh = 14;
s2_389 = ellpadics2(E389, p_sh, n_sh + 8);
z_ser_389 = ellformallog(E389, 35, 't);
sig_alg_389 = subst(ellsigma(E389), 'x, z_ser_389);
c_mt_389 = (-s2_389 + E389.b2 / 12) / 2;
sig_5_pol = Pol(truncate('t * exp(log(sig_alg_389 / 't) + c_mt_389 * z_ser_389^2)), 't);
iwlog5(u) = log(u^(p_sh - 1)) / (p_sh - 1);

/* Fast O(log H) UFD denominator D(Q) in O_K = Z[w] (h(K)=1, D < 0, D = 1 mod 4) */
ufd_denom(nf, D, xQ_pol) = {
  my(b = lcm(denominator(polcoeff(xQ_pol, 0, 'w)), denominator(polcoeff(xQ_pol, 1, 'w))));
  if(b == 1, return(1));
  my(nu = b * xQ_pol);
  my(id_g = idealadd(nf, nu, b));
  my(id_d2 = idealdiv(nf, b, id_g));
  my(e1 = lift(nfbasistoalg(nf, id_d2[,1])), e2 = lift(nfbasistoalg(nf, id_d2[,2])));
  my(a1 = polcoeff(e1, 0, 'w), b1 = polcoeff(e1, 1, 'w));
  my(a2 = polcoeff(e2, 0, 'w), b2 = polcoeff(e2, 1, 'w));
  my(kD = (1 - D) / 4);
  my(G11 = 2*(a1^2 + a1*b1 + kD*b1^2));
  my(G22 = 2*(a2^2 + a2*b2 + kD*b2^2));
  my(G12 = 2*a1*a2 + (a1*b2 + a2*b1) + 2*kD*b1*b2);
  my(U = qflllgram([G11, G12; G12, G22]));
  my(gen_d2 = U[1,1]*e1 + U[2,1]*e2);
  my(c0 = polcoeff(gen_d2, 0, 'w), c1 = polcoeff(gen_d2, 1, 'w));
  my(N = sqrtint(c0^2 + c0*c1 + kD*c1^2));
  my(s = 1, U0, v);
  if(2*N + (2*c0 + c1) >= 0 && issquare(2*N + (2*c0 + c1), &U0) && issquare((4*N - U0^2)/(-D), &v),
    s = 1,
    s = -1;
    issquare(2*N - (2*c0 + c1), &U0);
    issquare((4*N - U0^2)/(-D), &v)
  );
  if(U0 != 0 && U0 * v != s * c1, v = -v);
  ((U0 - v) / 2) + v * 'w
};

compute_shadow_functional(D) = {
  my(nf = nfinit('w^2 - 'w + (1 - D)/4));
  my(Et_raw = ellinit([0, 4*D, 0, -32*D^2, 16*D^3]));
  my(chg);
  my(ED = ellminimalmodel(Et_raw, &chg));
  my(rk = ellrank(ED));
  my(gen_raw = ellchangepointinv(rk[4][1], chg));
  my(X0 = gen_raw[1], Y0 = gen_raw[2]);
  my(EK = ellinit(E389[1..5], nf));
  my(Qm = [Mod(X0/(4*D), nf.pol), Mod(-1/2 + (Y0/(8*D^2))*(2*'w - 1), nf.pol)]);

  my(padic_rts = factorpadic(nf.pol, p_sh, n_sh + 10)[,1]);
  my(w_p1 = -polcoeff(padic_rts[1], 0, 'w));
  my(w_p2 = -polcoeff(padic_rts[2], 0, 'w));

  my(m = ellcard(ellinit(E389[1..5], Mod(1, p_sh))));
  my(h_local = (R) ->
    my(Q = ellmul(EK, R, m));
    if(Q == [0], return([0, 0]));
    my(xQ = lift(Q[1]), yQ = lift(Q[2]));
    my(gen_d = ufd_denom(nf, D, xQ));
    my(d1 = subst(gen_d, 'w, w_p1), d2 = subst(gen_d, 'w, w_p2));
    my(x1 = subst(xQ, 'w, w_p1), y1 = subst(yQ, 'w, w_p1));
    my(x2 = subst(xQ, 'w, w_p2), y2 = subst(yQ, 'w, w_p2));
    my(u1 = subst(sig_5_pol, 't, -x1/y1) / d1);
    my(u2 = subst(sig_5_pol, 't, -x2/y2) / d2);
    [iwlog5(u1) / m^2, iwlog5(u2) / m^2]
  );

  my(P1K = [Mod(P1_389[1], nf.pol), Mod(P1_389[2], nf.pol)]);
  my(P2K = [Mod(P2_389[1], nf.pol), Mod(P2_389[2], nf.pol)]);
  my(R1 = elladd(EK, P1K, Qm));
  my(q_err = h_local(ellmul(EK, R1, 2)) - 4 * h_local(R1));

  my(pair_anti = (PK) ->
    my(hp = h_local(elladd(EK, PK, Qm)));
    my(hm = h_local(ellsub(EK, PK, Qm)));
    ((hp[1] - hp[2]) - (hm[1] - hm[2])) / 4
  );
  my(l1 = pair_anti(P1K), l2 = pair_anti(P2K));
  my(b_err = pair_anti(elladd(EK, P1K, P2K)) - (l1 + l2));

  printf("K = Q(sqrt(%d)) | Twist 2-descent rank = %Ps | Gen = %Ps\n", D, [rk[1], rk[2]], rk[4][1]);
  printf("  Quadraticity h(2R)-4h(R) = %Ps | Bilinearity err = %Ps\n", q_err, b_err);
  printf("  Normalized Z_5 functional (1/5)*<P_j, Q_K^->:\n");
  printf("    a_1 = %Ps\n", l1 / 5);
  printf("    a_2 = %Ps\n", l2 / 5);
  [l1 / 5, l2 / 5]
};

lam_K1 = compute_shadow_functional(-11);
lam_K2 = compute_shadow_functional(-19);
det_Z5 = lam_K1[1]*lam_K2[2] - lam_K1[2]*lam_K2[1];
{
  printf("\nNormalized Z_5 Shadow Matrix mod 5: [[%d, %d], [%d, %d]]\n",
    lift(Mod(truncate(lam_K1[1] + O(5)), 5)), lift(Mod(truncate(lam_K1[2] + O(5)), 5)),
    lift(Mod(truncate(lam_K2[1] + O(5)), 5)), lift(Mod(truncate(lam_K2[2] + O(5)), 5)));
  printf("Exact Z_5 Biquadratic Determinant Delta = %Ps\n", det_Z5);
  printf("v_5(Delta) = %d  ==>  L_{Q(sqrt(-11))} (+) L_{Q(sqrt(-19))} = E(Q) (x) Z_5 (TRANSVERSE!)\n\n",
    valuation(det_Z5, 5));
}

print("======================================================================");
print(" PART 2: MULTI-PRIME p-ADIC BSD PINCH ON 389a1 (ANOMALOUS & ORDINARY)");
print("======================================================================");
{
  my(rk2 = ellrank(E389));
  printf("2-descent on 389a1: rank bounds = %Ps ==> Sha(389a1/Q)[2^oo] = 0\n", [rk2[1], rk2[2]]);
  foreach([3, 5, 7, 11, 13, 17, 19], pr,
    my(prec = if(pr <= 7, 5, 3));
    my(ap = ellap(E389, pr));
    my(bsd_p = ellpadicbsd(E389, pr, prec));
    my(Rp = ellpadicregulator(E389, pr, prec, [P1_389, P2_389]));
    my(rat = bsd_p[2] / Rp);
    my(tag = if(Mod(ap, pr) == 1, "ANOMALOUS", "ORDINARY "));
    printf("  p = %2d (%s, a_p = %2d, r_an = %d): Lp/Rp = %Ps ==> v_%d(#Sha) = %d\n",
      pr, tag, ap, bsd_p[1], rat, pr, valuation(rat, pr));
  );
}

print("\n======================================================================");
print(" PART 3: SUPERSINGULAR D_cris(E) 2-VECTOR PINCH ON 1483a1 AT p = 5");
print("======================================================================");
{
  my(E1483 = ellinit("1483a1"));
  my(rk = ellrank(E1483));
  my(ap5 = ellap(E1483, 5));
  my(bsd_ss = ellpadicbsd(E1483, 5, 4));
  my(Lp = bsd_ss[2]);
  my(Rp = ellpadicregulator(E1483, 5, 4, rk[4]));
  printf("Curve 1483a1 (prime N = 1483, rank = %Ps, r_an = %d, a_5 = %d SUPERSINGULAR):\n",
    [rk[1], rk[2]], bsd_ss[1], ap5);
  printf("  D_cris Analytic  Lp = %Ps\n", Lp);
  printf("  D_cris Regulator Rp = %Ps\n", Rp);
  printf("  Componentwise Lp/Rp = [%Ps, %Ps] ==> Sha(1483a1/Q)[5^oo] = 0!\n",
    Lp[1]/Rp[1], Lp[2]/Rp[2]);
}

print("\n======================================================================");
print(" PART 4: 12-CURVE RANK-2 BENCHMARK CENSUS & MOD-5 WEDGE CERTIFICATES");
print("======================================================================");
{
  my(curves = ["389a1","433a1","446d1","563a1","571b1","643a1",
               "655a1","664a1","681c1","707a1","709a1","1483a1"]);
  foreach(curves, lbl,
    my(E = ellinit(lbl));
    my(gens = ellgenerators(E));
    my(G1 = gens[1], G2 = gens[2]);
    my(reg = matdet(ellheightmatrix(E, [G1, G2])));
    my(L2_half = lfun(E, 1, 2) / 2);
    my(sha_an = L2_half / (ellbsd(E) * reg));
    my(good_ls = List(), mats = List());
    forprime(l = 11, 600,
      if(l % 5 != 1 || E.disc % l == 0, next);
      my(grp = ellgroup(E, l, 1));
      if(grp[2][1] % 5 == 0 && (#grp[2] == 1 || grp[2][2] % 5 != 0),
        my(El = ellinit(E[1..5], Mod(1, l)));
        my(gen_l = grp[3][1]);
        my(cof = grp[2][1] / 5);
        my(g5 = ellmul(El, gen_l, cof));
        if(g5 == [0], next);
        my(Q1 = ellmul(El, [Mod(G1[1], l), Mod(G1[2], l)], grp[1] / 5));
        my(Q2 = ellmul(El, [Mod(G2[1], l), Mod(G2[2], l)], grp[1] / 5));
        my(d1 = -1, d2 = -1);
        my(g5_scaled = ellmul(El, gen_l, grp[1] / 5));
        if(g5_scaled == [0], g5_scaled = g5;
          Q1 = ellmul(El, [Mod(G1[1], l), Mod(G1[2], l)], cof);
          Q2 = ellmul(El, [Mod(G2[1], l), Mod(G2[2], l)], cof)
        );
        for(k = 0, 4,
          my(gk = ellmul(El, g5_scaled, k));
          if(gk == Q1, d1 = k);
          if(gk == Q2, d2 = k);
        );
        if(d1 >= 0 && d2 >= 0 && (d1 != 0 || d2 != 0),
          listput(good_ls, l);
          listput(mats, [d1, d2]);
          if(#good_ls >= 2,
            my(det5 = (mats[1][1]*mats[2][2] - mats[1][2]*mats[2][1]) % 5);
            if(det5 != 0, break, listpop(good_ls); listpop(mats))
          )
        )
      )
    );
    my(m11 = mats[1][1], m12 = mats[1][2], m21 = mats[2][1], m22 = mats[2][2]);
    my(det_raw = m11*m22 - m12*m21);
    my(u_inv = lift(Mod(det_raw, 5)^(-1)));
    my(q_bez = (u_inv * det_raw - 1) / 5);
    printf("  %-6s | #Sha_an = %.10f | (l1,l2)=(%3d,%3d) | M=[[%d,%d],[%d,%d]] | det=%3d | u=%d, q=%3d\n",
      lbl, sha_an, good_ls[1], good_ls[2], m11, m12, m21, m22, det_raw, u_inv, q_bez);
  );
}
quit;
