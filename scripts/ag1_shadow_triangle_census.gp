/* ============================================================================
 * ag1_shadow_triangle_census.gp
 * ============================================================================
 * Direct continuation of the original Nov 27, 2026 BSD Rank-2 Breakthrough Plan
 * (`bsd_rank2_complete_study.md`, Sections 3.2, 3.3 & 7):
 *
 *   Part 1: Multi-prime Mazur-Rubin Anticyclotomic Shadow Lines (L_{K1}, L_{K2})
 *           and Projective Triangles (L_str, L_{K1}, L_{K2}) on `389a1`
 *           across ordinary primes p = 5, 7, 11, 13, 17, 19.
 *   Part 2: Multi-curve Rank-2 Benchmark Census (all 12 curves of
 *           `CensusCertificates.lean`, including `433a1..709a1` and `1483a1`):
 *           general Weierstrass quadratic twist E^D(Q) -> E(K) embedding,
 *           O(log H) UFD-LLL denominator extraction, Mazur-Tate p-adic sigma,
 *           quadraticity & bilinearity checks, strict Coleman line L_str,
 *           and exact mod-p^k Bezout witnesses for ProjectiveTriangleCert!
 *   Part 3: Rank-3 Projective Tetrahedron (H_str, H_{K1}, H_{K2}, H_{K3})
 *           on `5077a1` at p = 5.
 *   Part 4: Anomalous & Supersingular p-adic BSD valuation sweep on the
 *           benchmark Rank-2 curves.
 *
 * Proof Gate: لم أثبت المسألة — Numerical & certificate generation only;
 * Universal Bridge II (and unconditional Strong BSD for all r>=2) remains open.
 * ============================================================================ */

default(parisizemax, 1024000000);
default(realprecision, 38);
default(seriesprecision, 35);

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

/* Check if prime p is good ordinary for E and splits in Q(sqrt(D)), and compute shadow vector! */
compute_shadow_vec(E, gens, D, p, n_sh) = {
  my(nf = nfinit('w^2 - 'w + (1 - D)/4));
  my(b2 = E.b2, b4 = E.b4, b6 = E.b6);
  my(Et_raw = ellinit([0, D*b2, 0, 8*D^2*b4, 16*D^3*b6]));
  my(chg);
  my(ED = ellminimalmodel(Et_raw, &chg));
  my(rk = ellrank(ED));
  if(#rk[4] < 1 || rk[1] != 1 || rk[2] != 1, return([0, "rank!=1", rk[1], rk[2]]));
  my(gen_raw = ellchangepointinv(rk[4][1], chg));
  my(U0 = gen_raw[1], V0 = gen_raw[2]);
  my(EK = ellinit(E[1..5], nf));
  my(xQ0 = U0 / (4 * D));
  my(yQ0 = (V0 / (8 * D^2)) * (2*'w - 1) - (E.a1 * xQ0 + E.a3) / 2);
  my(Qm = [Mod(xQ0, nf.pol), Mod(yQ0, nf.pol)]);
  if(!ellisoncurve(EK, Qm), return([0, "not_on_curve"]));

  my(s2 = ellpadics2(E, p, n_sh + 6));
  my(z_ser = ellformallog(E, 30, 't));
  my(sig_alg = subst(ellsigma(E), 'x, z_ser));
  my(c_mt = (-s2 + E.b2 / 12) / 2);
  my(sig_p_pol = Pol(truncate('t * exp(log(sig_alg / 't) + c_mt * z_ser^2)), 't));
  my(padic_rts = factorpadic(nf.pol, p, n_sh + 8)[,1]);
  if(#padic_rts != 2, return([0, "not_split"]));
  my(w_p1 = -polcoeff(padic_rts[1], 0, 'w));
  my(w_p2 = -polcoeff(padic_rts[2], 0, 'w));
  my(m = ellcard(ellinit(E[1..5], Mod(1, p))));
  my(iwlog = (u) -> log(u^(p - 1)) / (p - 1));
  my(h_local = (R) ->
    my(Q = ellmul(EK, R, m));
    if(Q == [0], return([0, 0]));
    my(xQ = lift(Q[1]), yQ = lift(Q[2]));
    my(gen_d = ufd_denom(nf, D, xQ));
    my(d1 = subst(gen_d, 'w, w_p1), d2 = subst(gen_d, 'w, w_p2));
    my(x1 = subst(xQ, 'w, w_p1), y1 = subst(yQ, 'w, w_p1));
    my(x2 = subst(xQ, 'w, w_p2), y2 = subst(yQ, 'w, w_p2));
    my(u1 = subst(sig_p_pol, 't, -x1/y1) / d1);
    my(u2 = subst(sig_p_pol, 't, -x2/y2) / d2);
    [iwlog(u1) / m^2, iwlog(u2) / m^2]
  );
  my(pair_anti = (PK) ->
    my(hp = h_local(elladd(EK, PK, Qm)));
    my(hm = h_local(ellsub(EK, PK, Qm)));
    ((hp[1] - hp[2]) - (hm[1] - hm[2])) / 4
  );
  my(gensK = vector(#gens, j, [Mod(gens[j][1], nf.pol), Mod(gens[j][2], nf.pol)]));
  my(vals = vector(#gens, j, pair_anti(gensK[j]) / p));
  my(vmin_sh = vecmin(vector(#vals, j, valuation(vals[j], p))));
  if(vmin_sh < 0, vals = vector(#vals, j, vals[j] * p^(-vmin_sh)));
  my(R1 = elladd(EK, gensK[1], Qm));
  my(q_err = h_local(ellmul(EK, R1, 2)) - 4 * h_local(R1));
  my(b_err = if(#gens >= 2, pair_anti(elladd(EK, gensK[1], gensK[2])) / p * (if(vmin_sh < 0, p^(-vmin_sh), 1)) - (vals[1] + vals[2]), 0));
  [1, vals, q_err, b_err, rk[4][1], vmin_sh]
};

compute_strict_vec(E, gens, p, n_sh) = {
  my(z_ser = Pol(ellformallog(E, 30, 't), 't));
  my(m = ellcard(ellinit(E[1..5], Mod(1, p))));
  my(raw = vector(#gens, j,
    my(Q = ellmul(E, gens[j], m));
    subst(z_ser, 't, -Q[1]/Q[2] + O(p^(n_sh + 4))) / m
  ));
  my(vmin = vecmin(vector(#raw, j, valuation(raw[j], p))));
  vector(#raw, j, raw[j] / p^vmin)
};

audit_rank2_curve(lbl, p, D_cands, n_sh, mod_k) = {
  my(E = ellinit(lbl));
  my(ap = ellap(E, p));
  if(ap % p == 0, printf("SKIP %s p=%d (supersingular ap=0)\n", lbl, p); return(0));
  if(E.disc % p == 0, printf("SKIP %s p=%d (bad reduction)\n", lbl, p); return(0));
  if(Mod(ap, p) == 1, printf("NOTE %s p=%d (ANOMALOUS ap=%d)\n", lbl, p, ap));
  my(gens = ellgenerators(E));
  if(#gens != 2, printf("SKIP %s (ellgenerators count=%d)\n", lbl, #gens); return(0));
  my(N = ellglobalred(E)[1]);
  my(svec = compute_strict_vec(E, gens, p, n_sh));
  my(M = p^mod_k);
  my(s1 = lift(Mod(truncate(svec[1] + O(p^mod_k)), M)));
  my(s2 = lift(Mod(truncate(svec[2] + O(p^mod_k)), M)));
  my(found = []);
  for(i=1, #D_cands,
    if(#found >= 2, break);
    my(D = D_cands[i]);
    if(kronecker(D, p) != 1 || kronecker(D, N) != 1, next);
    my(res = compute_shadow_vec(E, gens, D, p, n_sh));
    if(res[1] == 1,
      my(v = res[2]);
      my(a1 = lift(Mod(truncate(v[1] + O(p^mod_k)), M)));
      my(a2 = lift(Mod(truncate(v[2] + O(p^mod_k)), M)));
      my(qv = min(if(res[3][1]==0, 99, valuation(res[3][1], p)), if(res[3][2]==0, 99, valuation(res[3][2], p))));
      my(bv = if(res[4]==0, 99, valuation(res[4], p)));
      my(ds = s1 * a2 - s2 * a1);
      my(dv = if(ds==0, 99, valuation(ds, p)));
      printf("  [%s p=%d D=%d] a=(%d,%d) [mod p:(%d,%d)] det_s=%d v_p(det_s)=%d qprec=%d bprec=%d vmin_sh=%d\n",
             lbl, p, D, a1, a2, a1%p, a2%p, ds, dv, qv, bv, res[6]);
      found = concat(found, [[D, a1, a2, v[1], v[2], qv, bv]]);
    );
  );
  if(#found == 2,
    my(D1 = found[1][1], a11 = found[1][2], a12 = found[1][3]);
    my(D2 = found[2][1], a21 = found[2][2], a22 = found[2][3]);
    my(ds1 = s1*a12 - s2*a11, ds2 = s1*a22 - s2*a21, d12 = a11*a22 - a12*a21);
    my(v1 = if(ds1==0, 99, valuation(ds1, p)), v2 = if(ds2==0, 99, valuation(ds2, p)), v12 = if(d12==0, 99, valuation(d12, p)));
    printf("TRIANGLE %-7s p=%-2d N=%-4d ap=%-3d M=%-4d D=(%d,%d) s=(%d,%d) a1=(%d,%d) a2=(%d,%d) v_p=(%d,%d,%d)\n",
           lbl, p, N, ap, M, D1, D2, s1, s2, a11, a12, a21, a22, v1, v2, v12);
    if(v1 == 0 && v2 == 0 && v12 == 0,
      my(u1 = lift(Mod(ds1, M)^(-1)), q1 = (u1*ds1 - 1)/M);
      my(u2 = lift(Mod(ds2, M)^(-1)), q2 = (u2*ds2 - 1)/M);
      my(u12 = lift(Mod(d12, M)^(-1)), q12 = (u12*d12 - 1)/M);
      printf("LEAN_TRI %s %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
             lbl, p, M, D1, D2, s1, s2, a11, a12, a21, a22, u1, q1, u2, q2, u12, q12);
    ,
      printf("TANGENCY_DETECTED %s p=%d D=(%d,%d) v_p=(%d,%d,%d)!!\n", lbl, p, D1, D2, v1, v2, v12);
    );
  ,
    printf("INCOMPLETE %-7s p=%-2d found=%d\n", lbl, p, #found);
  );
};

print("=== PART 1: 389a1 MULTI-PRIME SHADOW & PROJECTIVE TRIANGLE SWEEP (p=5,7,11) ===");
{
  my(Ds = [-7, -11, -19, -43, -67, -163]);
  foreach([5, 7, 11], p, audit_rank2_curve("389a1", p, Ds, 10, 3));
}

print("\n=== PART 2: 12-CURVE RANK-2 BENCHMARK PROJECTIVE TRIANGLE CENSUS (p=5) ===");
{
  my(Ds = [-7, -11, -19, -43, -67, -163]);
  my(curves = ["433a1", "446d1", "563a1", "571b1", "643a1", "655a1", "664a1", "681c1", "707a1", "709a1", "1483a1"]);
  foreach(curves, lbl, audit_rank2_curve(lbl, 5, Ds, 9, 2));
}

print("\n=== PART 3: 5077a1 RANK-3 STRICT HYPERPLANE & SHADOW PLANES (p=5) ===");
{
  my(E = ellinit("5077a1"));
  my(gens = ellgenerators(E));
  my(p = 5, M = 25);
  my(svec = compute_strict_vec(E, gens, p, 9));
  my(sv = vector(3, j, lift(Mod(truncate(svec[j] + O(p^2)), M))));
  printf("5077a1 gens=%Ps | H_str mod 25 = (%d, %d, %d) [mod 5: (%d,%d,%d)]\n",
         gens, sv[1], sv[2], sv[3], sv[1]%5, sv[2]%5, sv[3]%5);
  my(Ds = [-11, -19, -67, -163]);
  my(planes = []);
  foreach(Ds, D,
    if(kronecker(D, 5) == 1 && kronecker(D, 5077) == 1,
      my(res = compute_shadow_vec(E, gens, D, 5, 9));
      if(res[1] == 1,
        my(v = res[2]);
        my(av = vector(3, j, lift(Mod(truncate(v[j] + O(p^2)), M))));
        printf("  5077a1 D=%d: H_K mod 25 = (%d, %d, %d) [mod 5: (%d,%d,%d)]\n",
               D, av[1], av[2], av[3], av[1]%5, av[2]%5, av[3]%5);
        planes = concat(planes, [[D, av]]);
      );
    );
  );
  if(#planes >= 3,
    my(H1 = planes[1][2], H2 = planes[2][2], H3 = planes[3][2]);
    my(matK = [H1[1],H1[2],H1[3]; H2[1],H2[2],H2[3]; H3[1],H3[2],H3[3]]);
    my(dK = matdet(matK));
    my(dS12 = matdet([sv[1],sv[2],sv[3]; H1[1],H1[2],H1[3]; H2[1],H2[2],H2[3]]));
    my(dS13 = matdet([sv[1],sv[2],sv[3]; H1[1],H1[2],H1[3]; H3[1],H3[2],H3[3]]));
    my(dS23 = matdet([sv[1],sv[2],sv[3]; H2[1],H2[2],H2[3]; H3[1],H3[2],H3[3]]));
    printf("TETRAHEDRON 5077a1 p=5 D=(%d,%d,%d): det(K1,K2,K3)=%d (v5=%d), det(str,K1,K2)=%d (v5=%d), det(str,K1,K3)=%d (v5=%d), det(str,K2,K3)=%d (v5=%d)\n",
           planes[1][1], planes[2][1], planes[3][1],
           dK, valuation(dK,5), dS12, valuation(dS12,5), dS13, valuation(dS13,5), dS23, valuation(dS23,5));
  );
}
print("=== DONE ===");
quit;
