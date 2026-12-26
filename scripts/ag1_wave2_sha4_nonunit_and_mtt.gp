/* ============================================================================
 * ag1_wave2_sha4_nonunit_and_mtt.gp
 * ============================================================================
 * Track 3 of BSD Wave 2 Plan (`bsd_wave2_breakthrough_plan.md`):
 *   Part A: Mazur-Rubin Projective Triangles on all 3 minimal Rank-2 curves
 *           with non-trivial #Sha(E/Q) = 4 = 2^2: 194040co6, 194766c4, 226005g3!
 *   Part B: Projective Triangles / Tangencies at rare non-unit Reg_p primes
 *           (v_p(Reg_p) > r): 709a1@7 (+2), 655a1@7 (+1), 433a1@13 (+1), 707a1@29 (+1).
 *           (664a1@59 omitted from default batch because ellrank on large twists stalls.)
 *   Part C: Exact integer MTTPadicLCert Manin modular symbol exports matching
 *           `BSDRank2/ExplicitBDPWitness.lean` (`643a1@5, 433a1@7, 571b1@5, 707a1@5`
 *           at levelN=2, plus `709a1@5` at levelN=3 confirming v_5(L_5''(0)) = 3!).
 *
 * Proof Gate: لم أثبت المسألة — Numerical & certificate export only.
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
  if(hK > 6, return([0, "hK>6", hK]));
  my(kD = (1 - D)/4, nf = nfinit('w^2 - 'w + kD));
  my(chg, ED = ellminimalmodel(ellinit([0, D*E.b2, 0, 8*D^2*E.b4, 16*D^3*E.b6]), &chg));
  if(ellrootno(ED) != -1, return([0, "w!=-1", hK]));
  my(rk = iferr(ellrank(ED, 1), e, [0,0,0,[]]));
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
  my(va = vecmin(vector(#vals, j, padic_val_safe(vals[j], p))));
  my(nvals = vector(#vals, j, vals[j]/p^va));
  my(pp = vecmin(vector(#nvals, j, if(type(nvals[j])=="t_PADIC", padicprec(nvals[j], p), 999))));
  [1, nvals, va, min(padic_val_safe(qe[1],p), padic_val_safe(qe[2],p)), padic_val_safe(be,p), hK, pp]
};

strict_vec(E, gens, p, mod_k) = {
  my(z_s = Pol(ellformallog(E, 35, 't), 't), m = ellcard(ellinit(E[1..5], Mod(1, p))));
  my(rs = vector(#gens, j, my(Q=ellmul(E, gens[j], m)); subst(z_s, 't, -Q[1]/Q[2]+O(p^16))/m));
  my(vl = vecmin(vector(#rs, j, padic_val_safe(rs[j], p))));
  [vector(#rs, j, lift(Mod(truncate(rs[j]/p^vl + O(p^mod_k)), p^mod_k))), vl]
};

find_tri(E, gens, lbl, N, p, Ds) = {
  if(E.disc % p == 0, return(0));
  my(ap = ellap(E, p));
  if(ap % p == 0 || Mod(ap, p) == 1, return(0));
  my(M = p^2, st = strict_vec(E, gens, p, 2), s = st[1], s1 = s[1], s2 = s[2], found = []);
  for(i=1, #Ds,
    if(#found >= 3, break);
    my(D = Ds[i]);
    if(kronecker(D, p) != 1 || gcd(D, N) != 1, next);
    my(r = shadow_vec_safe(E, gens, D, p, 12));
    if(r[1]==1 && r[4]>=8 && r[5]>=8 && r[7]>=2,
      my(a1=lift(Mod(truncate(r[2][1]+O(p^2)),M)), a2=lift(Mod(truncate(r[2][2]+O(p^2)),M)));
      found = concat(found, [[D, r[6], a1, a2, r[3], r[4], r[5]]]);
    );
  );
  for(i=1, #found, for(j=i+1, #found,
    my(f1=found[i], f2=found[j]);
    my(ds1=s1*f1[4]-s2*f1[3], ds2=s1*f2[4]-s2*f2[3], d12=f1[3]*f2[4]-f1[4]*f2[3]);
    my(v1=padic_val_safe(ds1,p), v2=padic_val_safe(ds2,p), v12=padic_val_safe(d12,p));
    printf("TRI %-10s p=%-2d ap=%-3d M=%-4d vl=%d D=(%d[h%d],%d[h%d]) va=(%d,%d) q=(%d,%d) b=(%d,%d) v_p=(%d,%d,%d)\n",
      lbl, p, ap, M, st[2], f1[1], f1[2], f2[1], f2[2], f1[5], f2[5], f1[6], f2[6], f1[7], f2[7], v1, v2, v12);
    if(v1==0 && v2==0 && v12==0,
      my(u1=lift(Mod(ds1,M)^(-1)), q1=(u1*ds1-1)/M, u2=lift(Mod(ds2,M)^(-1)), q2=(u2*ds2-1)/M, u12=lift(Mod(d12,M)^(-1)), q12=(u12*d12-1)/M);
      printf("  LEAN_TRI %s %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
        lbl, p, M, f1[1], f2[1], s1, s2, f1[3], f1[4], f2[3], f2[4], u1, q1, u2, q2, u12, q12);
      return(1);
    ,
      printf("  NONTRANS s=(%d,%d) a1=(%d,%d) a2=(%d,%d) dets=(%d,%d,%d)\n", s1,s2,f1[3],f1[4],f2[3],f2[4],ds1,ds2,d12);
    );
  ));
  if(#found < 2, printf("TRI %-10s p=%-2d INCOMPLETE found=%d\n", lbl, p, #found));
  0;
};

export_mtt(lbl, p, levelN, maxVal, showChunks) = {
  my(E = ellinit(lbl), ap = ellap(E, p), q = p^(levelN+1));
  my(ms = msfromell(E, 1), mp = ms[1], vp = ms[2]);
  my(al = lift(polrootsmod('x^2 - ap*'x + p, p)));
  my(al0 = select(r -> r % p != 0, al)[1]);
  my(alpha = lift(Mod(lift(padicappr('x^2 - ap*'x + p, al0 + O(p^(levelN+4)))[1]), q)));
  my(alInv = lift(Mod(alpha, q)^(-1)));
  my(inv2 = lift(Mod(2, q)^(-1)), inv3 = lift(Mod(3, q)^(-1)), invPm1 = lift(Mod(p-1, q)^(-1)));
  my(p1 = p^levelN, p2 = p^(levelN+1), outer = p^(levelN-1), blk = p*p);
  my(c1 = lift(Mod(alInv, q)^(levelN+1)), c2 = lift(Mod(alInv, q)^(levelN+2)));
  my(r0 = 0, r1 = 0, r2 = 0, scale = 1, raw1 = [], raw0 = [], as_all = []);
  for(b = 0, outer - 1, for(off = 0, blk - 1,
    my(a = b*blk + off);
    if(a % p != 0,
      my(s1 = mseval(mp, vp, [a/p1, oo]), s0 = mseval(mp, vp, [a/p2, oo]));
      scale = lcm(scale, lcm(denominator(s1), denominator(s0)));
      raw1 = concat(raw1, [s1]); raw0 = concat(raw0, [s0]); as_all = concat(as_all, [a]);
    );
  ));
  for(i = 1, #as_all,
    my(a = as_all[i], m1 = scale*raw1[i], m0 = scale*raw0[i]);
    my(apow = lift(Mod(a, q)^(p-1)), t = lift(Mod(apow - 1, q)), t2 = (t*t)%q, t3 = (t2*t)%q);
    my(lp = lift(Mod((t - inv2*t2 + inv3*t3)*invPm1, q)), mu = c1*m1 - c2*m0);
    r0 = (r0 + mu) % q; r1 = (r1 + mu*lp) % q; r2 = (r2 + mu*lp*lp) % q;
  );
  r0 = lift(Mod(r0, q)); r1 = lift(Mod(r1, q)); r2 = lift(Mod(r2, q));
  printf("MTT_HEADER %s p=%d ap=%d levelN=%d maxVal=%d q=%d scale=%d alpha=%d alInv=%d inv2=%d inv3=%d invPm1=%d mom=(%d,%d,%d) v2=%d len=%d\n",
    lbl, p, ap, levelN, maxVal, q, scale, alpha, alInv, inv2, inv3, invPm1, r0, r1, r2, padic_val_safe(r2, p), #as_all);
  if(showChunks,
    my(idx = 1, ch1 = [], ch0 = []);
    for(b = 0, outer - 1,
      my(c_1 = [], c_0 = []);
      for(off = 0, blk - 1,
        if((b*blk + off) % p != 0,
          c_1 = concat(c_1, [scale*raw1[idx]]); c_0 = concat(c_0, [scale*raw0[idx]]); idx++;
        );
      );
      ch1 = concat(ch1, [c_1]); ch0 = concat(ch0, [c_0]);
    );
    printf("  M1_%s_p%d := %Ps\n  M0_%s_p%d := %Ps\n", lbl, p, ch1, lbl, p, ch0);
  );
};

main() = {
  my(DS = [-7,-11,-15,-19,-23,-31,-35,-39,-43,-47,-51,-55,-59,-67,-71,-79,-83,-87,-91,-95,-103,-107,-111,-115,-119,-123,-127,-131,-139,-143,-151,-155,-159,-163,-167,-179,-183,-191,-195,-199,-203,-211]);
  print("=== PART A: NON-TRIVIAL #Sha = 4 RANK-2 PROJECTIVE TRIANGLES ===");
  my(sha_jobs = [["194040co6", 194040, 13], ["194766c4", 194766, 5], ["226005g3", 226005, 17]]);
  for(k = 1, #sha_jobs,
    my(lbl = sha_jobs[k][1], N = sha_jobs[k][2], p = sha_jobs[k][3]);
    forell(c, N, N, if(c[1] == lbl, find_tri(ellinit(c[2]), c[3], lbl, N, p, DS)));
  );
  print("");
  print("=== PART B: RARE NON-UNIT Reg_p DEGENERACY PRIMES (v_p(Reg_p) > r) ===");
  my(reg_jobs = [["709a1", 7], ["655a1", 7], ["433a1", 13], ["707a1", 29]]);
  for(k = 1, #reg_jobs,
    my(lbl = reg_jobs[k][1], p = reg_jobs[k][2], E = ellinit(lbl));
    find_tri(E, ellgenerators(E), lbl, ellglobalred(E)[1], p, DS);
  );
  print("");
  print("=== PART C: MTTPadicLCert RAW MANIN MODULAR SYMBOL EXPORTS ===");
  export_mtt("643a1", 5, 2, 2, 1);
  export_mtt("433a1", 7, 2, 2, 1);
  export_mtt("571b1", 5, 2, 2, 1);
  export_mtt("707a1", 5, 2, 2, 1);
  export_mtt("709a1", 5, 2, 2, 0);
  export_mtt("709a1", 5, 3, 3, 0);
  print("=== DONE ===");
};

main();
quit;
