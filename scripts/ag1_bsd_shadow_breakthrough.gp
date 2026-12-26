/* ============================================================================
 * ag1_bsd_shadow_breakthrough.gp
 * ============================================================================
 * Fast O(log H), ZERO-factoring, GENERAL class-number (ANY h(K) >= 1)
 * Mazur-Rubin Anticyclotomic Shadow Lines, Projective Triangles (Rank 2),
 * First-Order Tangencies, Anomalous p^k-Pole Resonance (incl. 389a1 @ p=3!),
 * and Rank-3 Projective Tetrahedron (`5077a1`)!
 *
 * Key mathematical trick:
 *   For ANY imaginary quadratic field K = Q(sqrt(D)), D < 0, D = 1 mod 4,
 *   with class number h = h(K) (no bnfisprincipal factoring needed!):
 *   Given the denominator ideal I = D(Q)^2 = b / gcd(b, b*x(Q)) of x(Q),
 *   the ideal I^h = D(Q)^{2h} is ALWAYS principal. Its unique (up to +-1)
 *   shortest nonzero vector alpha under 2x2 LLL (qflllgram) satisfies
 *   (alpha) = D(Q)^{2h} unconditionally in O(log H) time!
 *   Hence for every prime p splitting in K (and any odd p, so (+-1)^(p-1)=1):
 *     lambda_i(Q) = (1 / (2*h)) * iwlog( sigma_p(z(Q))^{2*h} / alpha_i ).
 *   Wait: when D = -3 (units of order 6), skip D = -3 (we start at D = -7).
 *
 * Also avoids the PARI/GP quirk `O(p^k) == 0` -> 1 by using `t_INT` check
 * before `valuation(..., p)`.
 *
 * Directly advances Sections 3.2, 3.3, and 7 of the original Nov 27, 2026
 * BSD Rank-2 Breakthrough Plan (`bsd_rank2_complete_study.md`).
 *
 * Proof Gate: لم أثبت المسألة — Numerical & kernel-certificate generation only.
 * ============================================================================ */

default(parisizemax, 1024000000);
default(realprecision, 42);
default(seriesprecision, 35);

padic_val_safe(x, p) = {
  if(type(x) == "t_INT" && x == 0, return(999));
  valuation(x, p)
};

/* Principal generator alpha of I^hK = D(Q)^{2*hK} via 2x2 qflllgram (ZERO factoring!) */
lll_denom_pow_gen(nf, D, hK, xQ_pol) = {
  my(b = lcm(denominator(polcoeff(xQ_pol, 0, 'w)), denominator(polcoeff(xQ_pol, 1, 'w))));
  if(b == 1, return([1, 1]));
  my(nu = b * xQ_pol);
  my(id_g = idealadd(nf, nu, b));
  my(id_d2 = idealdiv(nf, b, id_g));
  my(id_p = if(hK == 1, id_d2, idealpow(nf, id_d2, hK)));
  my(e1 = lift(nfbasistoalg(nf, id_p[,1])), e2 = lift(nfbasistoalg(nf, id_p[,2])));
  my(a1 = polcoeff(e1, 0, 'w), b1 = polcoeff(e1, 1, 'w));
  my(a2 = polcoeff(e2, 0, 'w), b2 = polcoeff(e2, 1, 'w));
  my(kD = (1 - D) / 4);
  my(G11 = 2*(a1^2 + a1*b1 + kD*b1^2));
  my(G22 = 2*(a2^2 + a2*b2 + kD*b2^2));
  my(G12 = 2*a1*a2 + (a1*b2 + a2*b1) + 2*kD*b1*b2);
  my(U = qflllgram([G11, G12; G12, G22]));
  my(alpha = U[1,1]*e1 + U[2,1]*e2);
  my(c0 = polcoeff(alpha, 0, 'w), c1 = polcoeff(alpha, 1, 'w));
  my(norm_a = c0^2 + c0*c1 + kD*c1^2);
  my(norm_I = idealnorm(nf, id_p));
  [alpha, norm_a == norm_I]
};

compute_shadow_any_hK(E, gens, D, p, n_sh) = {
  my(kD = (1 - D) / 4);
  my(pol = 'w^2 - 'w + kD);
  my(nf = nfinit(pol));
  my(hK = quadclassunit(D)[1]);
  if(hK > 7, return([0, "hK>7", hK]));
  my(Et_raw = ellinit([0, D*E.b2, 0, 8*D^2*E.b4, 16*D^3*E.b6]));
  my(chg, ED = ellminimalmodel(Et_raw, &chg));
  my(rk = ellrank(ED));
  if(#rk[4] < 1 || rk[1] != 1 || rk[2] != 1, return([0, "rank!=1", hK]));
  my(gen_raw = ellchangepointinv(rk[4][1], chg));
  my(xQ0 = gen_raw[1]/(4*D), yQ0 = (gen_raw[2]/(8*D^2))*(2*'w-1) - (E.a1*xQ0+E.a3)/2);
  my(EK = ellinit(E[1..5], nf), Qm = [Mod(xQ0, nf.pol), Mod(yQ0, nf.pol)]);
  if(!ellisoncurve(EK, Qm), return([0, "not_on_curve", hK]));

  my(n_pad = n_sh + 10 + 4*hK);
  my(s2 = ellpadics2(E, p, n_pad));
  my(z_ser = ellformallog(E, 35, 't));
  my(sig_alg = subst(ellsigma(E), 'x, z_ser));
  my(sig_p_pol = Pol(truncate('t * exp(log(sig_alg/'t) + ((-s2 + E.b2/12)/2)*z_ser^2)), 't));
  my(rt = factorpadic(nf.pol, p, n_pad + 4)[,1]);
  if(#rt != 2, return([0, "not_split", hK]));
  my(wp1 = -polcoeff(rt[1], 0, 'w), wp2 = -polcoeff(rt[2], 0, 'w));
  my(m = ellcard(ellinit(E[1..5], Mod(1, p))));
  my(iwlog = (u) -> log(u^(p-1))/(p-1));
  my(bad_norm = 0);
  my(h_local = (R) ->
    my(Q = ellmul(EK, R, m));
    if(Q == [0], return([0, 0]));
    my(xQ = lift(Q[1]), yQ = lift(Q[2]));
    my(gp = lll_denom_pow_gen(nf, D, hK, xQ));
    if(!gp[2], bad_norm = 1; return([0, 0]));
    my(alpha = gp[1]);
    my(a1 = subst(alpha,'w,wp1), a2 = subst(alpha,'w,wp2));
    if(a1 == 0 || a2 == 0, bad_norm = 2; return([0, 0]));
    my(x1 = subst(xQ,'w,wp1), y1 = subst(yQ,'w,wp1), x2 = subst(xQ,'w,wp2), y2 = subst(yQ,'w,wp2));
    if(y1 == 0 || y2 == 0, bad_norm = 3; return([0, 0]));
    my(s_1 = subst(sig_p_pol,'t,-x1/y1), s_2 = subst(sig_p_pol,'t,-x2/y2));
    if(s_1 == 0 || s_2 == 0, bad_norm = 4; return([0, 0]));
    my(u1 = s_1^(2*hK) / a1, u2 = s_2^(2*hK) / a2);
    if(valuation(u1, p) != 0 || valuation(u2, p) != 0, bad_norm = 5; return([0, 0]));
    [iwlog(u1)/(2*hK*m^2), iwlog(u2)/(2*hK*m^2)]
  );
  my(pa = (PK) ->
    my(hp = h_local(elladd(EK, PK, Qm)), hm = h_local(ellsub(EK, PK, Qm)));
    if(bad_norm, return(0));
    ((hp[1]-hp[2])-(hm[1]-hm[2]))/4
  );
  my(gensK = vector(#gens, j, [Mod(gens[j][1], nf.pol), Mod(gens[j][2], nf.pol)]));
  my(vals = vector(#gens, j, pa(gensK[j])));
  if(bad_norm, return([0, strprintf("bad_norm_%d", bad_norm), hK]));
  my(R1 = elladd(EK, gensK[1], Qm));
  my(h2R = h_local(ellmul(EK, R1, 2)), hR = h_local(R1));
  if(bad_norm, return([0, strprintf("bad_norm_%d", bad_norm), hK]));
  my(q_err = h2R - 4*hR);
  my(b_err = if(#gens >= 2, pa(elladd(EK, gensK[1], gensK[2])) - (vals[1]+vals[2]), 0));
  if(bad_norm, return([0, strprintf("bad_norm_%d", bad_norm), hK]));
  my(qv = min(padic_val_safe(q_err[1], p), padic_val_safe(q_err[2], p)));
  my(bv = padic_val_safe(b_err, p));
  my(va = vecmin(vector(#vals, j, padic_val_safe(vals[j], p))));
  my(nvals = vector(#vals, j, vals[j] / p^va));
  my(raw_p_prec = vecmin(vector(#nvals, j, if(type(nvals[j])=="t_PADIC", padicprec(nvals[j], p), 999))));
  [1, nvals, va, qv, bv, hK, raw_p_prec]
};

compute_strict_norm(E, gens, p, n_sh) = {
  my(z_ser = Pol(ellformallog(E, 35, 't), 't));
  my(m = ellcard(ellinit(E[1..5], Mod(1, p))));
  my(raw = vector(#gens, j,
    my(Q = ellmul(E, gens[j], m));
    subst(z_ser, 't, -Q[1]/Q[2] + O(p^(n_sh + 4))) / m
  ));
  my(vl = vecmin(vector(#raw, j, padic_val_safe(raw[j], p))));
  [vector(#raw, j, raw[j] / p^vl), vl]
};

run_rank2(lbl, p, Ds, n_sh, mod_k, want_n) = {
  my(E = ellinit(lbl), ap = ellap(E, p), N = ellglobalred(E)[1]);
  if(ap % p == 0 || E.disc % p == 0, printf("SKIP %-7s p=%-2d (ss/bad)\n", lbl, p); return(0));
  my(gens = ellgenerators(E));
  my(st = compute_strict_norm(E, gens, p, n_sh));
  my(svec = st[1], vl = st[2], M = p^mod_k);
  my(s1 = lift(Mod(truncate(svec[1] + O(p^mod_k)), M)));
  my(s2 = lift(Mod(truncate(svec[2] + O(p^mod_k)), M)));
  my(anom = (Mod(ap, p) == 1));
  my(found = []);
  for(i=1, #Ds,
    if(#found >= want_n, break);
    my(D = Ds[i]);
    if(kronecker(D, p) != 1 || kronecker(D, N) != 1, next);
    my(res = compute_shadow_any_hK(E, gens, D, p, n_sh));
    if(res[1] == 1,
      my(v = res[2], va = res[3], qv = res[4], bv = res[5], hK = res[6], pp = res[7]);
      if(qv >= mod_k + 4 && bv >= mod_k + 4 && pp >= mod_k,
        my(a1 = lift(Mod(truncate(v[1] + O(p^mod_k)), M)));
        my(a2 = lift(Mod(truncate(v[2] + O(p^mod_k)), M)));
        my(ds = s1*a2 - s2*a1, dv = padic_val_safe(ds, p));
        printf("  [%s p=%d D=%d h=%d] a=(%d,%d) va=%d vl=%d v_s=%d det_s=%d qv=%d bv=%d prec=%d\n",
               lbl, p, D, hK, a1, a2, va, vl, dv, ds, qv, bv, pp);
        found = concat(found, [[D, hK, a1, a2, va, dv, qv, bv]]);
      ,
        printf("  [LOWPREC %s p=%d D=%d h=%d] qv=%d bv=%d prec=%d\n", lbl, p, D, hK, qv, bv, pp);
      );
    );
  );
  if(#found >= 2,
    my(f1 = found[1], f2 = found[2]);
    my(d12 = f1[3]*f2[4] - f1[4]*f2[3], v12 = padic_val_safe(d12, p));
    printf("R2 %-7s p=%-2d ap=%-3d anom=%d M=%-4d D=(%d[h%d],%d[h%d]) s=(%d,%d) va=(%d,%d) vl=%d v_p=(%d,%d,%d)\n",
           lbl, p, ap, anom, M, f1[1], f1[2], f2[1], f2[2], s1, s2, f1[5], f2[5], vl, f1[6], f2[6], v12);
    if(f1[6]==0 && f2[6]==0 && v12==0,
      my(ds1 = s1*f1[4]-s2*f1[3], ds2 = s1*f2[4]-s2*f2[3]);
      my(u1 = lift(Mod(ds1, M)^(-1)), q1 = (u1*ds1 - 1)/M);
      my(u2 = lift(Mod(ds2, M)^(-1)), q2 = (u2*ds2 - 1)/M);
      my(u12 = lift(Mod(d12, M)^(-1)), q12 = (u12*d12 - 1)/M);
      printf("  LEAN_TRI %s %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
             lbl, p, M, f1[1], f2[1], s1, s2, f1[3], f1[4], f2[3], f2[4], u1, q1, u2, q2, u12, q12);
    ,
      my(ds1 = s1*f1[4]-s2*f1[3], ds2 = s1*f2[4]-s2*f2[3]);
      printf("  TANGENT  %s p=%d D=(%d,%d) s=(%d,%d) a1=(%d,%d) a2=(%d,%d) ds1=%d ds2=%d d12=%d\n",
             lbl, p, f1[1], f2[1], s1, s2, f1[3], f1[4], f2[3], f2[4], ds1, ds2, d12);
    );
  ,
    printf("R2 %-7s p=%-2d ap=%-3d anom=%d INCOMPLETE found=%d\n", lbl, p, ap, anom, #found);
  );
};

/* Fundamental discriminants D < -4, D = 1 mod 4 (covering h(K) >= 1) */
DS = [-7, -11, -15, -19, -23, -31, -35, -39, -43, -47, -51, -55, -59, -67, -71, -79, -83, -87, -91, -95, -103, -107, -111, -115, -119, -123, -127, -131, -139, -143, -151, -155, -159, -163, -167, -179, -183, -191, -195, -199, -203, -211, -215, -219, -223, -227, -231, -235, -239, -247, -251, -255, -259, -263, -267, -271, -283, -291, -295, -299];

print("=== SECTION A: 389a1 MULTI-PRIME (INCL. ANOMALOUS p=3!) ===");
foreach([3, 5, 7, 11, 13, 17, 19], p, run_rank2("389a1", p, DS, 12, if(p<=5, 3, if(p<=11, 3, 2)), 2));

print("\n=== SECTION B: ALL 9 OTHER GOOD-ORDINARY BENCHMARK RANK-2 CURVES (p = 5) ===");
foreach(["433a1", "446d1", "563a1", "571b1", "643a1", "664a1", "681c1", "707a1", "709a1"], lbl, run_rank2(lbl, 5, DS, 12, 2, 2));

run_rank3_5077(p, mod_k) = {
  my(E = ellinit("5077a1"), gens = ellgenerators(E), M = p^mod_k, ap = ellap(E, p));
  if(ap % p == 0 || E.disc % p == 0, printf("SKIP 5077a1 p=%d (ss/bad)\n", p); return(0));
  my(st = compute_strict_norm(E, gens, p, 12));
  my(sv = vector(3, j, lift(Mod(truncate(st[1][j] + O(p^mod_k)), M))));
  my(anom = (Mod(ap, p) == 1));
  printf("\n--- 5077a1 p=%d ap=%d anom=%d M=%d H_str=(%d,%d,%d) [vl=%d] ---\n",
         p, ap, anom, M, sv[1], sv[2], sv[3], st[2]);
  my(planes = []);
  for(i=1, #DS,
    if(#planes >= 3, break);
    my(D = DS[i]);
    if(kronecker(D, p) != 1 || kronecker(D, 5077) != -1, next);
    my(res = compute_shadow_any_hK(E, gens, D, p, 12));
    if(res[1] == 1 && res[4] >= mod_k + 4 && res[5] >= mod_k + 4 && res[7] >= mod_k,
      my(av = vector(3, j, lift(Mod(truncate(res[2][j] + O(p^mod_k)), M))));
      printf("  5077a1 p=%d D=%d (h=%d, va=%d, q=%d, b=%d, prec=%d): H_K=(%d,%d,%d)\n",
             p, D, res[6], res[3], res[4], res[5], res[7], av[1], av[2], av[3]);
      planes = concat(planes, [[D, res[6], av]]);
    );
  );
  if(#planes == 3,
    my(H1 = planes[1][3], H2 = planes[2][3], H3 = planes[3][3]);
    my(dK = matdet([H1[1],H1[2],H1[3]; H2[1],H2[2],H2[3]; H3[1],H3[2],H3[3]]));
    my(dS12 = matdet([sv[1],sv[2],sv[3]; H1[1],H1[2],H1[3]; H2[1],H2[2],H2[3]]));
    my(dS13 = matdet([sv[1],sv[2],sv[3]; H1[1],H1[2],H1[3]; H3[1],H3[2],H3[3]]));
    my(dS23 = matdet([sv[1],sv[2],sv[3]; H2[1],H2[2],H2[3]; H3[1],H3[2],H3[3]]));
    printf("TETRA 5077a1 p=%d M=%d D=(%d[h%d],%d[h%d],%d[h%d]) H_str=(%d,%d,%d)\n",
           p, M, planes[1][1], planes[1][2], planes[2][1], planes[2][2], planes[3][1], planes[3][2],
           sv[1], sv[2], sv[3]);
    printf("  v_p=(%d, %d, %d, %d) | dets=(%d, %d, %d, %d)\n",
           padic_val_safe(dK,p), padic_val_safe(dS12,p), padic_val_safe(dS13,p), padic_val_safe(dS23,p),
           dK, dS12, dS13, dS23);
    if(padic_val_safe(dK,p)==0 && padic_val_safe(dS12,p)==0 && padic_val_safe(dS13,p)==0 && padic_val_safe(dS23,p)==0,
      my(uK=lift(Mod(dK,M)^(-1)), qK=(uK*dK-1)/M);
      my(u12=lift(Mod(dS12,M)^(-1)), q12=(u12*dS12-1)/M);
      my(u13=lift(Mod(dS13,M)^(-1)), q13=(u13*dS13-1)/M);
      my(u23=lift(Mod(dS23,M)^(-1)), q23=(u23*dS23-1)/M);
      printf("  LEAN_TETRA 5077a1 %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
             M, sv[1], sv[2], sv[3], H1[1], H1[2], H1[3], H2[1], H2[2], H2[3], H3[1], H3[2], H3[3],
             uK, qK, u12, q12, u13, q13, u23, q23);
    );
  ,
    printf("TETRA 5077a1 p=%d INCOMPLETE found=%d\n", p, #planes);
  );
};

print("\n=== SECTION C: 5077a1 RANK-3 PROJECTIVE TETRAHEDRON (p = 5, 7, 11) ===");
foreach([5, 7, 11], p, run_rank3_5077(p, 2));
print("=== DONE ===");
quit;
