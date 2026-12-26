/* ============================================================================
 * ag1_wave3_rank5_multiprime.gp
 * ============================================================================
 * Track 4 of BSD Wave 3:
 *   Multi-prime Rank-5 Projective 5-Simplex atlas on 19047851a1 (N = 19047851)
 *   across ordinary non-anomalous primes p = 11, 13, 17, 19 (and 23, 29 if fast),
 *   plus Rank-4 4-Simplex on 234446a1 at p = 17, 19!
 *
 * Proof Gate: لم أثبت المسألة — Concrete local projective certificates only.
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

find_small_twists(E, N, dmax, hmax, max_ht, want) = {
  my(tw = []);
  forstep(D = -7, -dmax, -4,
    if(!isfundamental(D) || kronecker(D, N) != -1, next);
    my(hK = quadclassunit(D)[1]);
    if(hK > hmax, next);
    my(chg, ED = ellminimalmodel(ellinit([0, D*E.b2, 0, 8*D^2*E.b4, 16*D^3*E.b6]), &chg));
    my(rk = iferr(ellrank(ED, 1), e, [0,0,0,[]]));
    if(rk[1] == 1 && rk[2] == 1 && #rk[4] >= 1,
      my(gr = ellchangepointinv(rk[4][1], chg));
      my(ht = max(abs(numerator(gr[1])), denominator(gr[1])));
      if(ht <= max_ht, tw = concat(tw, [[D, hK, gr]]));
    );
    if(#tw >= want, break);
  );
  tw;
};

eval_prime(E, gens, lbl, p, ap, tw, print_bez_once) = {
  my(r = #gens, m = p + 1 - ap, M = p^2);
  my(spl = select(t -> kronecker(t[1], p) == 1, tw));
  if(#spl < r, printf("SKIP %s p=%d (#spl=%d < %d)\n", lbl, p, #spl, r); return(0));
  my(z_s = Pol(ellformallog(E, 35, 't), 't));
  my(rs = vector(r, j, my(Q=ellmul(E, gens[j], m)); subst(z_s,'t,-Q[1]/Q[2]+O(p^16))/m));
  my(vl = vecmin(vector(r, j, padic_val_safe(rs[j], p))));
  my(sv = vector(r, j, lift(Mod(truncate(rs[j]/p^vl + O(p^2)), M))));
  my(planes = []);
  for(ti = 1, #spl,
    if(#planes >= r, break);
    my(D = spl[ti][1], hK = spl[ti][2], gr = spl[ti][3]);
    my(kD = (1-D)/4, nf = nfinit('w^2-'w+kD));
    my(xQ0 = gr[1]/(4*D), yQ0 = (gr[2]/(8*D^2))*(2*'w-1)-(E.a1*xQ0+E.a3)/2);
    my(EK = ellinit(E[1..5], nf), Qm = [Mod(xQ0, nf.pol), Mod(yQ0, nf.pol)]);
    my(n_pad = 16 + 4*hK, s2 = ellpadics2(E, p, n_pad), z_ser = ellformallog(E, 35, 't));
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
      planes = concat(planes, [[D, hK, va, qv, bv, av]]);
    );
  );
  if(#planes == r,
    my(allR = concat([sv], vector(r, i, planes[i][6])));
    my(ds = vector(r+1, skip, my(rows = select(i -> i != skip, vector(r+1, t, t))); matdet(matrix(r, r, a, b, allR[rows[a]][b]))));
    my(vs = vector(r+1, k, padic_val_safe(ds[k], p)));
    printf("SIMPLEX%d %s p=%-2d ap=%-3d m=%-2d M=%-3d vl=%d D=%Ps v_p=%Ps\n", r, lbl, p, ap, m, M, vl, vector(r, i, planes[i][1]), vs);
    printf("  H_str=%Ps | rows=%Ps\n", sv, vector(r, i, planes[i][6]));
    printf("  dets=%Ps\n", ds);
    if(print_bez_once && vs == vector(r+1, k, 0),
      for(skip = 1, r+1,
        my(rows = select(i -> i != skip, vector(r+1, t, t)));
        my(matM = matrix(r, r, a, b, allR[rows[a]][b]));
        my(matU = lift(Mod(matadjoint(matM), M) * Mod(matdet(matM), M)^(-1)));
        my(matQ = (matU * matM - matid(r)) / M);
        printf("  BEZ%d skip=%d\n    U=%Ps\n    Q=%Ps\n", r, skip, matU, matQ);
      );
      return(1);
    );
  ,
    printf("INCOMPLETE %s p=%d found=%d/%d\n", lbl, p, #planes, r);
  );
  0;
};

main() = {
  my(E5 = ellinit([0, 0, 1, -79, 342]), g5 = [[-10,11],[-8,21],[-7,23],[-6,24],[-3,23]]);
  my(tw5 = find_small_twists(E5, 19047851, 320, 8, 10^14, 18));
  printf("=== TRACK 4A: 19047851a1 (RANK 5) MULTI-PRIME 5-SIMPLEX ATLAS (#tw=%d) ===\n", #tw5);
  my(ps5 = [11, 13, 17, 19, 23, 29], printed = 0);
  for(k = 1, #ps5,
    my(p = ps5[k], ap = ellap(E5, p));
    if(E5.disc % p != 0 && ap % p != 0 && Mod(ap, p) != 1,
      my(did = eval_prime(E5, g5, "19047851a1", p, ap, tw5, !printed));
      if(did, printed = 1);
    ,
      printf("SKIP_BAD_ANOM 19047851a1 p=%d ap=%d\n", p, ap);
    );
  );
  print("");
  print("=== TRACK 4B: 234446a1 (RANK 4) ADDITIONAL PRIMES (p=17, 19) ===");
  my(E4 = ellinit([1, -1, 0, -79, 289]), g4 = ellgenerators(E4));
  my(tw4 = find_small_twists(E4, 234446, 260, 6, 10^14, 16));
  my(ps4 = [17, 19], pr4 = 0);
  for(k = 1, #ps4,
    my(p = ps4[k], ap = ellap(E4, p));
    if(E4.disc % p != 0 && ap % p != 0 && Mod(ap, p) != 1,
      my(did = eval_prime(E4, g4, "234446a1", p, ap, tw4, !pr4));
      if(did, pr4 = 1);
    );
  );
  print("=== DONE ===");
};
main();
quit;
