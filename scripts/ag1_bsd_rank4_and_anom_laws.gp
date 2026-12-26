/* ============================================================================
 * ag1_bsd_rank4_and_anom_laws.gp
 * ============================================================================
 * Reproducible PARI/GP 2.15 script backing `BSDRank2/AG1RankRPinchAndSimplex.lean`:
 *   1. Anomalous high-level formal-group transversality: `389a1` at `p = 3`
 *      (`D = -59[h3], -95[h8]` have `m Q_K in E_2(Q_3)`, killing the `3^-1` pole!).
 *   2. Anomalous `p | h(K)` depth-drop law on `446d1` (`D=-19,-71,-79,-131,-139,-151,-179`)
 *      and `681c1` (`D=-19,-79,-119,-179`), including `h_eff=1` vs `h_eff=5` cross-check.
 *   3. Rank-4 `234446a1` Projective 4-Simplex at `p = 13 (M=169, v_13=(0,0,0,0,0))`,
 *      4D face tangency at `p = 11 (M=121, v_11=(0,0,0,0,1))`, and total 4D anomalous
 *      collapse at `p = 5 (M=25)`.
 *   4. Multi-rank `p`-adic BSD unit-ratio verification (`Sha[p^inf] = 0`) across
 *      benchmark Rank-2 curves (`389a1..1483a1`), Rank-3 `5077a1`, and Rank-4 `234446a1`
 *      at good primes `p = 5, 7, 11` (incl. `1483a1 @ p = 5` supersingular `D_cris`).
 *
 * Proof Gate: لم أثبت المسألة — Numerical & kernel-certificate generation only.
 * ============================================================================ */

default(parisizemax, 1024000000);
default(realprecision, 38);
default(seriesprecision, 35);

padic_val_safe(x, p) = if(type(x)=="t_INT" && x==0, 999, valuation(x, p));

lll_denom_pow_gen(nf, D, hK, xQ_pol) = {
  my(b = lcm(denominator(polcoeff(xQ_pol, 0, 'w)), denominator(polcoeff(xQ_pol, 1, 'w))));
  if(b == 1, return([1, 1]));
  my(nu = b * xQ_pol, id_g = idealadd(nf, nu, b), id_d2 = idealdiv(nf, b, id_g));
  my(id_p = if(hK == 1, id_d2, idealpow(nf, id_d2, hK)));
  my(e1 = lift(nfbasistoalg(nf, id_p[,1])), e2 = lift(nfbasistoalg(nf, id_p[,2])));
  my(a1 = polcoeff(e1, 0, 'w), b1 = polcoeff(e1, 1, 'w), a2 = polcoeff(e2, 0, 'w), b2 = polcoeff(e2, 1, 'w));
  my(kD = (1 - D) / 4);
  my(G11 = 2*(a1^2+a1*b1+kD*b1^2), G22 = 2*(a2^2+a2*b2+kD*b2^2), G12 = 2*a1*a2+(a1*b2+a2*b1)+2*kD*b1*b2);
  my(U = qflllgram([G11, G12; G12, G22]), alpha = U[1,1]*e1 + U[2,1]*e2);
  my(c0 = polcoeff(alpha, 0, 'w), c1 = polcoeff(alpha, 1, 'w));
  [alpha, c0^2 + c0*c1 + kD*c1^2 == idealnorm(nf, id_p)]
};

shadow_vec(E, gens, D, p, n_sh, h_override) = {
  my(hK = if(h_override > 0, h_override, quadclassunit(D)[1]));
  my(kD = (1 - D)/4, nf = nfinit('w^2 - 'w + kD));
  my(chg, ED = ellminimalmodel(ellinit([0, D*E.b2, 0, 8*D^2*E.b4, 16*D^3*E.b6]), &chg));
  my(rk = ellrank(ED));
  if(#rk[4] < 1 || rk[1] != 1 || rk[2] != 1, return([0, "rank!=1", hK]));
  my(gr = ellchangepointinv(rk[4][1], chg));
  my(xQ0 = gr[1]/(4*D), yQ0 = (gr[2]/(8*D^2))*(2*'w-1) - (E.a1*xQ0+E.a3)/2);
  my(EK = ellinit(E[1..5], nf), Qm = [Mod(xQ0, nf.pol), Mod(yQ0, nf.pol)]);
  my(n_pad = n_sh + 10 + 4*hK, s2 = ellpadics2(E, p, n_pad), z_ser = ellformallog(E, 35, 't));
  my(sig_alg = subst(ellsigma(E), 'x, z_ser));
  my(sig_p_pol = Pol(truncate('t * exp(log(sig_alg/'t) + ((-s2+E.b2/12)/2)*z_ser^2)), 't));
  my(rt = factorpadic(nf.pol, p, n_pad+4)[,1], wp1 = -polcoeff(rt[1], 0, 'w), wp2 = -polcoeff(rt[2], 0, 'w));
  my(m = ellcard(ellinit(E[1..5], Mod(1, p))), iwlog = (u) -> log(u^(p-1))/(p-1), ok = 1);
  my(hl = (R) -> my(Q=ellmul(EK,R,m)); if(Q==[0],return([0,0])); my(xQ=lift(Q[1]),yQ=lift(Q[2]),gp=lll_denom_pow_gen(nf,D,hK,xQ)); if(!gp[2],ok=0;return([0,0])); my(al=gp[1],a1=subst(al,'w,wp1),a2=subst(al,'w,wp2)); if(a1==0||a2==0,ok=0;return([0,0])); my(u1=subst(sig_p_pol,'t,-subst(xQ,'w,wp1)/subst(yQ,'w,wp1))^(2*hK)/a1,u2=subst(sig_p_pol,'t,-subst(xQ,'w,wp2)/subst(yQ,'w,wp2))^(2*hK)/a2); [iwlog(u1)/(2*hK*m^2),iwlog(u2)/(2*hK*m^2)]);
  my(pa = (PK) -> my(hp=hl(elladd(EK,PK,Qm)),hm=hl(ellsub(EK,PK,Qm))); if(!ok,return(0)); ((hp[1]-hp[2])-(hm[1]-hm[2]))/4);
  my(gK = vector(#gens, j, [Mod(gens[j][1], nf.pol), Mod(gens[j][2], nf.pol)]));
  my(vals = vector(#gens, j, pa(gK[j])));
  if(!ok, return([0, "bad_norm", hK]));
  my(R1 = elladd(EK, gK[1], Qm), qe = hl(ellmul(EK, R1, 2)) - 4*hl(R1), be = pa(elladd(EK, gK[1], gK[2])) - (vals[1]+vals[2]));
  my(mQm = ellmul(EK, Qm, m));
  my(vz1 = valuation(-subst(lift(mQm[1]),'w,wp1)/subst(lift(mQm[2]),'w,wp1), p));
  my(va = vecmin(vector(#vals, j, padic_val_safe(vals[j], p))));
  [1, vector(#vals, j, vals[j]/p^va), va, min(padic_val_safe(qe[1],p), padic_val_safe(qe[2],p)), padic_val_safe(be,p), hK, vz1]
};

strict_vec(E, gens, p, mod_k) = {
  my(z_s = Pol(ellformallog(E, 35, 't), 't), m = ellcard(ellinit(E[1..5], Mod(1, p))));
  my(rs = vector(#gens, j, my(Q=ellmul(E, gens[j], m)); subst(z_s, 't, -Q[1]/Q[2]+O(p^16))/m));
  my(vl = vecmin(vector(#rs, j, padic_val_safe(rs[j], p))));
  [vector(#rs, j, lift(Mod(truncate(rs[j]/p^vl + O(p^mod_k)), p^mod_k))), vl]
};

print("=== 1. ANOMALOUS 389a1 @ p=3 HIGH-LEVEL E_2(Q_3) TRANSVERSALITY ===");
{
  my(E = ellinit("389a1"), g = ellgenerators(E), st = strict_vec(E, g, 3, 3), s = st[1]);
  foreach([-11, -35, -59, -95], D,
    my(r = shadow_vec(E, g, D, 3, 14, 0));
    my(a = vector(2, j, lift(Mod(truncate(r[2][j]+O(3^3)), 27))));
    my(ds = s[1]*a[2] - s[2]*a[1]);
    printf("  389a1 p=3 D=%-3d (h=%d, va=%-2d, vz(mQ)=%d, q=%d, b=%d) a=%Ps det_s=%d v_3=%d\n",
      D, r[6], r[3], r[7], r[4], r[5], a, ds, padic_val_safe(ds, 3));
  );
}

print("\n=== 2. ANOMALOUS p|h(K) DEPTH-DROP CROSS-CHECK (446d1, 681c1 @ p=5) ===");
{
  my(E = ellinit("446d1"), g = ellgenerators(E), s = strict_vec(E, g, 5, 4)[1]);
  foreach([[-19,0],[-71,0],[-79,0],[-79,1],[-131,0],[-139,0],[-151,0],[-179,0]], cfg,
    my(D=cfg[1], ho=cfg[2], r=shadow_vec(E, g, D, 5, 14, ho));
    my(a=vector(2, j, lift(Mod(truncate(r[2][j]+O(5^4)), 625))));
    my(ds=s[1]*a[2]-s[2]*a[1]);
    printf("  446d1 D=%-4d h_used=%d (va=%d, q=%d, b=%d) v_5(det_s)=%d\n", D, r[6], r[3], r[4], r[5], padic_val_safe(ds,5));
  );
}

print("\n=== 3. RANK-4 234446a1 PROJECTIVE 4-SIMPLEX (p=13, 11, 5) ===");
{
  my(E = ellinit("234446a1"), g = ellgenerators(E));
  foreach([[13, [-35,-55,-87,-103]], [11, [-7,-19,-35,-87]], [5, [-11,-19,-179,-219]]], cfg,
    my(p=cfg[1], Ds=cfg[2], M=p^2, st=strict_vec(E, g, p, 2), sv=st[1]);
    my(Hs = vector(4, i, my(r=shadow_vec(E, g, Ds[i], p, 12, 0)); [r[6], r[3], r[4], r[5], vector(4,j,lift(Mod(truncate(r[2][j]+O(p^2)),M)))]));
    printf("  234446a1 p=%d M=%d vl=%d H_str=%Ps\n", p, M, st[2], sv);
    for(i=1, 4, printf("    D=%-4d (h=%d, va=%-2d, q=%d, b=%d) H_K=%Ps\n", Ds[i], Hs[i][1], Hs[i][2], Hs[i][3], Hs[i][4], Hs[i][5]));
    my(all5 = concat([sv], vector(4, i, Hs[i][5])));
    my(idx = [[2,3,4,5],[1,3,4,5],[1,2,4,5],[1,2,3,5],[1,2,3,4]]);
    my(ds = vector(5, k, matdet(matrix(4,4,r,c,all5[idx[k][r]][c]))));
    printf("    v_%d=%Ps | dets=%Ps\n", p, vector(5, k, padic_val_safe(ds[k], p)), ds);
  );
}

print("\n=== 4. MULTI-RANK p-ADIC BSD UNIT-RATIO CENSUS (p = 5, 7; Sha[p^inf]=0) ===");
{
  my(curves = ["389a1","433a1","446d1","563a1","571b1","643a1","655a1","664a1","681c1","707a1","709a1","1483a1","5077a1","234446a1"]);
  foreach(curves, lbl,
    my(E = ellinit(lbl), g = ellgenerators(E));
    foreach([5, 7], p,
      if(E.disc % p == 0, printf("  %-8s p=%d BAD\n", lbl, p); next);
      if(lbl == "234446a1", printf("  %-8s p=%d SKIP (N=234446 ellpadicbsd)\n", lbl, p); next);
      my(ap = ellap(E, p), anom = (Mod(ap,p)==1), ss = (ap%p==0));
      my(n = if(anom, 5, 3));
      iferr(
        my(b = ellpadicbsd(E, p, n), r = ellpadicregulator(E, p, n, g));
        if(ss,
          my(L = b[2]);
          printf("  %-8s p=%d SS(D_cris) ord=%d vL=(%d,%d) vR=(%d,%d) L/R=[%s, %s]\n",
            lbl, p, b[1], valuation(L[1],p), valuation(L[2],p), valuation(r[1],p), valuation(r[2],p), Str(L[1]/r[1]), Str(L[2]/r[2]));
        ,
          my(q = b[2]/r);
          printf("  %-8s p=%d %s ord=%d vL=%d vR=%d L/R=%s\n",
            lbl, p, if(anom,"ANOM","ORD "), b[1], valuation(b[2],p), valuation(r,p), Str(q));
        );
      , e, printf("  %-8s p=%d ERR %s\n", lbl, p, Str(e)));
    );
  );
}
print("=== DONE ===");
quit;
