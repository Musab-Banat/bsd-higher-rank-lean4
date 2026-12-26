/* ============================================================================
 * ag1_wave3_degen_and_mtt.gp
 * ============================================================================
 * Track 2 of BSD Wave 3:
 *   Part A: Complete rare non-unit Reg_p degeneracy primes:
 *             - 234446a1 @ p=7 (Rank-4, v_exc=+1, M=49) -> 4-Simplex check!
 *             - 664a1 @ p=59 (Rank-2, v_exc=+1, M=3481, fast bounded search)
 *   Part B: Additional exact MTTPadicLCert Bridge-I exports:
 *             - 655a1 @ p=7 (non-unit Reg_7? Check v_7(L_7''(0))!)
 *             - 194766c4 @ p=5 (#Sha=4 Rank-2 curve? Check if levelN=2 works!)
 *             - 563a1 @ p=7, 433a1 @ p=5 (anomalous check), 709a1 @ p=5 (levelN=3)
 *             - 681c1 @ p=7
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

eval_simplex_r(E, gens, lbl, N, p, dmax, hmax, max_ht) = {
  my(r = #gens, ap = ellap(E, p), m = p + 1 - ap, M = p^2);
  my(z_s = Pol(ellformallog(E, 35, 't), 't));
  my(rs = vector(r, j, my(Q=ellmul(E, gens[j], m)); subst(z_s,'t,-Q[1]/Q[2]+O(p^16))/m));
  my(vl = vecmin(vector(r, j, padic_val_safe(rs[j], p))));
  my(sv = vector(r, j, lift(Mod(truncate(rs[j]/p^vl + O(p^2)), M))));
  printf("\n=== %s (rank=%d) p=%d ap=%d m=%d M=%d vl=%d H_str=%Ps ===\n", lbl, r, p, ap, m, M, vl, sv);
  my(planes = []);
  forstep(D = -7, -dmax, -4,
    if(#planes >= r, break);
    if(!isfundamental(D) || gcd(abs(D), N) > 1 || kronecker(D, p) != 1, next);
    my(hK = quadclassunit(D)[1]);
    if(hK > hmax, next);
    my(chg, ED = ellminimalmodel(ellinit([0, D*E.b2, 0, 8*D^2*E.b4, 16*D^3*E.b6]), &chg));
    if(ellrootno(ED) != -1, next);
    my(rk = iferr(ellrank(ED, 1), e, [0,0,0,[]]));
    if(rk[1] != 1 || rk[2] != 1 || #rk[4] < 1, next);
    my(gr = ellchangepointinv(rk[4][1], chg));
    my(ht = max(abs(numerator(gr[1])), denominator(gr[1])));
    if(ht > max_ht, next);
    my(kD = (1-D)/4, nf = nfinit('w^2-'w+kD));
    my(xQ0 = gr[1]/(4*D), yQ0 = (gr[2]/(8*D^2))*(2*'w-1)-(E.a1*xQ0+E.a3)/2);
    my(EK = ellinit(E[1..5], nf), Qm = [Mod(xQ0, nf.pol), Mod(yQ0, nf.pol)]);
    my(n_pad = 18 + 4*hK, s2 = ellpadics2(E, p, n_pad), z_ser = ellformallog(E, 35, 't));
    my(sig_alg = subst(ellsigma(E), 'x, z_ser));
    my(sig_p_pol = Pol(truncate('t*exp(log(sig_alg/'t)+((-s2+E.b2/12)/2)*z_ser^2)), 't));
    my(rt = factorpadic(nf.pol, p, n_pad+4)[,1], wp1 = -polcoeff(rt[1], 0, 'w), wp2 = -polcoeff(rt[2], 0, 'w));
    my(iwlog = (u) -> log(u^(p-1))/(p-1), ok = 1);
    my(hl = (R) -> my(Q=ellmul(EK,R,m)); if(Q==[0],return([0,0])); my(xQ=lift(Q[1]),yQ=lift(Q[2]),gp=lll_denom_pow_gen(nf,D,hK,xQ)); if(!gp[2],ok=0;return([0,0])); my(al=gp[1],a1=subst(al,'w,wp1),a2=subst(al,'w,wp2)); if(a1==0||a2==0,ok=0;return([0,0])); my(x1=subst(xQ,'w,wp1),y1=subst(yQ,'w,wp1),x2=subst(xQ,'w,wp2),y2=subst(yQ,'w,wp2)); if(y1==0||y2==0,ok=0;return([0,0])); my(s_1=subst(sig_p_pol,'t,-x1/y1),s_2=subst(sig_p_pol,'t,-x2/y2)); if(s_1==0||s_2==0,ok=0;return([0,0])); my(u1=s_1^(2*hK)/a1,u2=s_2^(2*hK)/a2); if(valuation(u1,p)!=0||valuation(u2,p)!=0,ok=0;return([0,0])); [iwlog(u1)/(2*hK*m^2),iwlog(u2)/(2*hK*m^2)]);
    my(pa = (PK) -> my(hp=hl(elladd(EK,PK,Qm)),hm=hl(ellsub(EK,PK,Qm))); if(!ok,return(0)); ((hp[1]-hp[2])-(hm[1]-hm[2]))/4);
    my(gK = vector(r, j, [Mod(gens[j][1], nf.pol), Mod(gens[j][2], nf.pol)]));
    my(vals = vector(r, j, pa(gK[j])));
    if(!ok, next);
    my(R1 = elladd(EK, gK[1], Qm), qe = hl(ellmul(EK, R1, 2)) - 4*hl(R1), be = pa(elladd(EK, gK[1], gK[2])) - (vals[1]+vals[2]));
    my(va = vecmin(vector(r, j, padic_val_safe(vals[j], p))));
    my(qv = min(padic_val_safe(qe[1], p), padic_val_safe(qe[2], p)), bv = padic_val_safe(be, p));
    if(qv >= 8 && bv >= 8 && va < 900,
      my(av = vector(r, j, lift(Mod(truncate(vals[j]/p^va + O(p^2)), M))));
      planes = concat(planes, [[D, hK, av]]);
      printf("  D=%-4d (h=%d, va=%d, q=%d, b=%d): H_K=%Ps\n", D, hK, va, qv, bv, av);
    );
  );
  if(#planes == r,
    my(allR = concat([sv], vector(r, i, planes[i][3])));
    my(ds = vector(r+1, skip, my(rows = select(i -> i != skip, vector(r+1, t, t))); matdet(matrix(r, r, a, b, allR[rows[a]][b]))));
    my(vs = vector(r+1, k, padic_val_safe(ds[k], p)));
    printf("SIMPLEX%d %s p=%d M=%d D=%Ps\n  v_%d=%Ps | dets=%Ps\n", r, lbl, p, M, vector(r, i, planes[i][1]), p, vs, ds);
    if(vs == vector(r+1, k, 0),
      for(skip = 1, r+1,
        my(rows = select(i -> i != skip, vector(r+1, t, t)));
        my(matM = matrix(r, r, a, b, allR[rows[a]][b]));
        my(matU = lift(Mod(matadjoint(matM), M) * Mod(matdet(matM), M)^(-1)));
        my(matQ = (matU * matM - matid(r)) / M);
        printf("  BEZ%d skip=%d\n    M=%Ps\n    U=%Ps\n    Q=%Ps\n", r, skip, matM, matU, matQ);
      );
    );
  ,
    printf("INCOMPLETE %s p=%d found=%d/%d\n", lbl, p, #planes, r);
  );
};

export_mtt(lbl, p, levelN, showChunks) = {
  my(E = ellinit(lbl), ap = ellap(E, p), q = p^(levelN+1));
  if(E.disc % p == 0 || ap % p == 0, printf("MTT_SKIP %s p=%d ap=%d\n", lbl, p, ap); return(0));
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
  printf("MTT_HEADER %s p=%d ap=%d levelN=%d q=%d scale=%d alpha=%d alInv=%d inv2=%d inv3=%d invPm1=%d mom=(%d,%d,%d) v2=%d len=%d\n",
    lbl, p, ap, levelN, q, scale, alpha, alInv, inv2, inv3, invPm1, r0, r1, r2, padic_val_safe(r2, p), #as_all);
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
  print("=== PART A: NON-UNIT Reg_p COMPLETION (234446a1@7 & 664a1@59) ===");
  /* 234446a1: y^2 + xy = x^3 - x^2 - 79x + 289 */
  my(E4 = ellinit([1, -1, 0, -79, 289]), g4 = ellgenerators(E4));
  printf("234446a1 gens=%Ps\n", g4);
  eval_simplex_r(E4, g4, "234446a1", 234446, 7, 300, 6, 10^14);
  my(E664 = ellinit("664a1"), g664 = ellgenerators(E664));
  eval_simplex_r(E664, g664, "664a1", 664, 59, 120, 4, 10^12);
  print("");
  print("=== PART B: ADDITIONAL MTTPadicLCert EXPORTS (655a1@7, 681c1@7, 709a1@7, 563a1@7) ===");
  export_mtt("655a1", 7, 2, 1);
  export_mtt("681c1", 7, 2, 1);
  export_mtt("709a1", 7, 2, 0);
  export_mtt("563a1", 7, 2, 1);
  print("=== DONE ===");
};
main();
quit;
