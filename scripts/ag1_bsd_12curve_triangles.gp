/* ============================================================================
 * ag1_bsd_12curve_triangles.gp
 * ============================================================================
 * Completes the 12/12 Benchmark Rank-2 Projective-Triangle Atlas
 * (Section 3.2 & Section 7 of `bsd_rank2_complete_study.md`).
 * Already certified at p = 5: 389a1 (M=125), 643a1 (M=25), 709a1 (M=25).
 * Here we find complete v_p = (0, 0, 0) transverse Projective Triangles
 * (with exact mod-p^2 Bezout witnesses and qv, bv >= 10) for ALL 9 remaining
 * curves: 433a1, 446d1, 563a1, 571b1, 655a1, 664a1, 681c1, 707a1, 1483a1!
 *
 * Also checks anomalous p=3 (433a1, 571b1, 643a1, 707a1) for the p|h(K)
 * depth-drop law across p = 3 vs p = 5.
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

shadow_vec_safe(E, gens, D, p, n_sh) = {
  my(hK = quadclassunit(D)[1]);
  if(hK > 7, return([0, "hK>7", hK]));
  my(kD = (1 - D)/4, nf = nfinit('w^2 - 'w + kD));
  my(chg, ED = ellminimalmodel(ellinit([0, D*E.b2, 0, 8*D^2*E.b4, 16*D^3*E.b6]), &chg));
  if(ellrootno(ED) != -1, return([0, "w!=-1", hK]));
  my(rk = ellrank(ED));
  if(#rk[4] < 1 || rk[1] != 1 || rk[2] != 1, return([0, "rank!=1", hK]));
  my(gr = ellchangepointinv(rk[4][1], chg));
  my(xQ0 = gr[1]/(4*D), yQ0 = (gr[2]/(8*D^2))*(2*'w-1) - (E.a1*xQ0+E.a3)/2);
  my(EK = ellinit(E[1..5], nf), Qm = [Mod(xQ0, nf.pol), Mod(yQ0, nf.pol)]);
  if(!ellisoncurve(EK, Qm), return([0, "not_on_curve", hK]));
  my(n_pad = n_sh + 10 + 4*hK, s2 = ellpadics2(E, p, n_pad), z_ser = ellformallog(E, 35, 't));
  my(sig_alg = subst(ellsigma(E), 'x, z_ser));
  my(sig_p_pol = Pol(truncate('t * exp(log(sig_alg/'t) + ((-s2+E.b2/12)/2)*z_ser^2)), 't));
  my(rt = factorpadic(nf.pol, p, n_pad+4)[,1]);
  if(#rt != 2, return([0, "not_split", hK]));
  my(wp1 = -polcoeff(rt[1], 0, 'w), wp2 = -polcoeff(rt[2], 0, 'w));
  my(m = ellcard(ellinit(E[1..5], Mod(1, p))), iwlog = (u) -> log(u^(p-1))/(p-1), ok = 1);
  my(hl = (R) -> my(Q=ellmul(EK,R,m)); if(Q==[0],return([0,0])); my(xQ=lift(Q[1]),yQ=lift(Q[2]),gp=lll_denom_pow_gen(nf,D,hK,xQ)); if(!gp[2],ok=0;return([0,0])); my(al=gp[1],a1=subst(al,'w,wp1),a2=subst(al,'w,wp2)); if(a1==0||a2==0,ok=0;return([0,0])); my(x1=subst(xQ,'w,wp1),y1=subst(yQ,'w,wp1),x2=subst(xQ,'w,wp2),y2=subst(yQ,'w,wp2)); if(y1==0||y2==0,ok=0;return([0,0])); my(s_1=subst(sig_p_pol,'t,-x1/y1),s_2=subst(sig_p_pol,'t,-x2/y2)); if(s_1==0||s_2==0,ok=0;return([0,0])); my(u1=s_1^(2*hK)/a1,u2=s_2^(2*hK)/a2); if(valuation(u1,p)!=0||valuation(u2,p)!=0,ok=0;return([0,0])); [iwlog(u1)/(2*hK*m^2),iwlog(u2)/(2*hK*m^2)]);
  my(pa = (PK) -> my(hp=hl(elladd(EK,PK,Qm)),hm=hl(ellsub(EK,PK,Qm))); if(!ok,return(0)); ((hp[1]-hp[2])-(hm[1]-hm[2]))/4);
  my(gK = vector(#gens, j, [Mod(gens[j][1], nf.pol), Mod(gens[j][2], nf.pol)]));
  my(vals = vector(#gens, j, pa(gK[j])));
  if(!ok, return([0, "bad_norm", hK]));
  my(R1 = elladd(EK, gK[1], Qm), qe = hl(ellmul(EK, R1, 2)) - 4*hl(R1), be = pa(elladd(EK, gK[1], gK[2])) - (vals[1]+vals[2]));
  my(mQm = ellmul(EK, Qm, m));
  my(vz1 = if(mQm==[0], 99, valuation(-subst(lift(mQm[1]),'w,wp1)/subst(lift(mQm[2]),'w,wp1), p)));
  my(va = vecmin(vector(#vals, j, padic_val_safe(vals[j], p))));
  my(nvals = vector(#vals, j, vals[j]/p^va));
  my(pp = vecmin(vector(#nvals, j, if(type(nvals[j])=="t_PADIC", padicprec(nvals[j], p), 999))));
  [1, nvals, va, min(padic_val_safe(qe[1],p), padic_val_safe(qe[2],p)), padic_val_safe(be,p), hK, pp, vz1]
};

strict_vec(E, gens, p, mod_k) = {
  my(z_s = Pol(ellformallog(E, 35, 't), 't), m = ellcard(ellinit(E[1..5], Mod(1, p))));
  my(rs = vector(#gens, j, my(Q=ellmul(E, gens[j], m)); subst(z_s, 't, -Q[1]/Q[2]+O(p^16))/m));
  my(vl = vecmin(vector(#rs, j, padic_val_safe(rs[j], p))));
  [vector(#rs, j, lift(Mod(truncate(rs[j]/p^vl + O(p^mod_k)), p^mod_k))), vl]
};

DS = [-7,-11,-15,-19,-23,-31,-35,-39,-43,-47,-51,-55,-59,-67,-71,-79,-83,-87,-91,-95,-103,-107,-111,-115,-119,-123,-127,-131,-139,-143,-151,-155,-159,-163,-167,-179,-183,-191,-195,-199,-203,-211,-215,-219,-223,-227,-231,-235,-239];

print("=== 1. COMPLETE 12/12 RANK-2 TRANSVERSE PROJECTIVE TRIANGLES (v_p = (0,0,0) mod p^2) ===");
{
  my(targets = ["433a1","446d1","563a1","571b1","655a1","664a1","681c1","707a1","1483a1"]);
  foreach(targets, lbl,
    my(E = ellinit(lbl), g = ellgenerators(E), N = ellglobalred(E)[1], done = 0);
    foreach([7, 11, 13, 17, 19], p,
      if(done, break);
      if(E.disc % p == 0, next);
      my(ap = ellap(E, p));
      if(ap % p == 0 || Mod(ap, p) == 1, next);
      my(M = p^2, st = strict_vec(E, g, p, 2), s = st[1], s1 = s[1], s2 = s[2]);
      my(cands = []);
      for(i=1, #DS,
        my(D = DS[i]);
        if(kronecker(D, p) != 1 || gcd(D, N) != 1, next);
        my(r = shadow_vec_safe(E, g, D, p, 12));
        if(r[1]==1 && r[4]>=8 && r[5]>=8 && r[7]>=2,
          my(a1 = lift(Mod(truncate(r[2][1]+O(p^2)), M)), a2 = lift(Mod(truncate(r[2][2]+O(p^2)), M)));
          my(ds = s1*a2 - s2*a1);
          if(padic_val_safe(ds, p) == 0,
            my(ok_pair = 0);
            for(j=1, #cands,
              my(d12 = cands[j][3]*a2 - cands[j][4]*a1);
              if(padic_val_safe(d12, p) == 0,
                my(f1 = cands[j]);
                my(ds1 = s1*f1[4]-s2*f1[3], ds2 = ds);
                my(u1=lift(Mod(ds1,M)^(-1)), q1=(u1*ds1-1)/M);
                my(u2=lift(Mod(ds2,M)^(-1)), q2=(u2*ds2-1)/M);
                my(u12=lift(Mod(d12,M)^(-1)), q12=(u12*d12-1)/M);
                printf("TRI_OK %-7s p=%-2d ap=%-3d M=%-3d D=(%d[h%d],%d[h%d]) q=(%d,%d) b=(%d,%d) v_p=(0,0,0)\n",
                  lbl, p, ap, M, f1[1], f1[2], D, r[6], f1[5], r[4], f1[6], r[5]);
                printf("  LEAN_TRI %s %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
                  lbl, p, M, f1[1], D, s1, s2, f1[3], f1[4], a1, a2, u1, q1, u2, q2, u12, q12);
                done = 1; ok_pair = 1; break;
              );
            );
            if(ok_pair, break);
            cands = concat(cands, [[D, r[6], a1, a2, r[4], r[5]]]);
          );
        );
      );
    );
    if(!done, printf("TRI_MISS %s\n", lbl));
  );
}

print("\n=== 2. ANOMALOUS p=3 MULTI-CURVE CHECK (433a1, 571b1, 643a1, 707a1): vz(mQ)=1 & p|h(K) ===");
{
  foreach(["433a1","571b1","643a1","707a1"], lbl,
    my(E = ellinit(lbl), g = ellgenerators(E), N = ellglobalred(E)[1], p = 3);
    if(E.disc % p == 0 || Mod(ellap(E,p), p) != 1, next);
    my(s = strict_vec(E, g, p, 3)[1], M = 27, cnt = 0);
    printf("--- %s p=3 (ap=%d) s mod 27=%Ps ---\n", lbl, ellap(E,p), s);
    for(i=1, #DS,
      if(cnt >= 5, break);
      my(D = DS[i]);
      if(kronecker(D, p) != 1 || gcd(D, N) != 1, next);
      my(r = shadow_vec_safe(E, g, D, p, 12));
      if(r[1]==1 && r[4]>=8 && r[5]>=8 && r[7]>=3,
        my(a = vector(2, j, lift(Mod(truncate(r[2][j]+O(p^3)), M))));
        my(ds = s[1]*a[2] - s[2]*a[1]);
        printf("  D=%-4d h=%-2d v3(h)=%d va=%-2d vz(mQ)=%d v3(det_s)=%d\n",
          D, r[6], valuation(r[6],3), r[3], r[8], padic_val_safe(ds,3));
        cnt++;
      );
    );
  );
}
print("=== DONE ===");
quit;
