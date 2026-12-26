/* ============================================================================
 * ag1_wave2_rank5_simplex.gp
 * ============================================================================
 * Track 4 of BSD Wave 2 Breakthrough Plan (`bsd_wave2_breakthrough_plan.md`):
 *   First-ever Rank-5 Projective 5-Simplex (`6` hyperplanes in P^4(Z/p^2 Z))
 *   on 19047851a1: y^2 + y = x^3 - 79x + 342 (prime conductor N = 19047851).
 *   Computes H_str and 5 small-height rank-1 anticyclotomic twists H_{K_i},
 *   checks all 6 minors det(M_skip) mod p^2, and exports U*M = I_5 + p^2*Q.
 *
 * Proof Gate: لم أثبت المسألة — Concrete local projective certificate only.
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
  my(a1 = polcoeff(e1, 0, 'w), b1 = polcoeff(e1, 1, 'w));
  my(a2 = polcoeff(e2, 0, 'w), b2 = polcoeff(e2, 1, 'w));
  my(kD = (1 - D) / 4);
  my(G11 = 2*(a1^2+a1*b1+kD*b1^2), G22 = 2*(a2^2+a2*b2+kD*b2^2), G12 = 2*a1*a2+(a1*b2+a2*b1)+2*kD*b1*b2);
  my(U = qflllgram([G11, G12; G12, G22]), alpha = U[1,1]*e1 + U[2,1]*e2);
  my(c0 = polcoeff(alpha, 0, 'w), c1 = polcoeff(alpha, 1, 'w));
  [alpha, c0^2 + c0*c1 + kD*c1^2 == idealnorm(nf, id_p)]
};

find_rank5_twists(E, N, dmax, hmax, max_ht, want) = {
  my(tw = []);
  forstep(D = -7, -dmax, -4,
    if(!isfundamental(D), next);
    if(kronecker(D, N) != -1, next);
    my(hK = quadclassunit(D)[1]);
    if(hK > hmax, next);
    my(chg, ED = ellminimalmodel(ellinit([0, D*E.b2, 0, 8*D^2*E.b4, 16*D^3*E.b6]), &chg));
    my(rk = iferr(ellrank(ED, 1), e, [0,0,0,[]]));
    if(rk[1] == 1 && rk[2] == 1 && #rk[4] >= 1,
      my(gr = ellchangepointinv(rk[4][1], chg));
      my(ht = max(abs(numerator(gr[1])), denominator(gr[1])));
      if(ht <= max_ht,
        tw = concat(tw, [[D, hK, gr, ht]]);
        printf("TWIST D=%-4d h=%d ht=%.2e\n", D, hK, ht*1.0);
      );
    );
    if(#tw >= want, break);
  );
  tw;
};

eval_prime_simplex5(E, gens, p, ap, spl) = {
  my(m = p + 1 - ap, M = p^2);
  my(z_s = Pol(ellformallog(E, 35, 't), 't));
  my(rs = vector(5, j, my(Q=ellmul(E, gens[j], m)); subst(z_s,'t,-Q[1]/Q[2]+O(p^16))/m));
  my(vl = vecmin(vector(5, j, padic_val_safe(rs[j], p))));
  my(sv = vector(5, j, lift(Mod(truncate(rs[j]/p^vl + O(p^2)), M))));
  printf("\n=== 19047851a1 p=%d ap=%d m=%d M=%d vl=%d H_str=%Ps ===\n", p, ap, m, M, vl, sv);
  my(planes = []);
  for(ti = 1, #spl,
    if(#planes >= 5, break);
    my(D = spl[ti][1], hK = spl[ti][2], gr = spl[ti][3]);
    my(kD = (1-D)/4, nf = nfinit('w^2-'w+kD));
    my(xQ0 = gr[1]/(4*D), yQ0 = (gr[2]/(8*D^2))*(2*'w-1)-(E.a1*xQ0+E.a3)/2);
    my(EK = ellinit(E[1..5], nf), Qm = [Mod(xQ0, nf.pol), Mod(yQ0, nf.pol)]);
    my(n_pad = 16 + 4*hK, s2 = ellpadics2(E, p, n_pad), z_ser = ellformallog(E, 35, 't));
    my(sig_alg = subst(ellsigma(E), 'x, z_ser));
    my(sig_p_pol = Pol(truncate('t*exp(log(sig_alg/'t)+((-s2+E.b2/12)/2)*z_ser^2)), 't));
    my(rt = factorpadic(nf.pol, p, n_pad+4)[,1], wp1 = -polcoeff(rt[1], 0, 'w), wp2 = -polcoeff(rt[2], 0, 'w));
    my(iwlog = (u) -> log(u^(p-1))/(p-1), ok = 1);
    my(hl = (R) ->
      my(Q = ellmul(EK, R, m));
      if(Q == [0], return([0,0]));
      my(xQ = lift(Q[1]), yQ = lift(Q[2]), gp = lll_denom_pow_gen(nf, D, hK, xQ));
      if(!gp[2], ok = 0; return([0,0]));
      my(al = gp[1], a1 = subst(al,'w,wp1), a2 = subst(al,'w,wp2));
      if(a1 == 0 || a2 == 0, ok = 0; return([0,0]));
      my(x1 = subst(xQ,'w,wp1), y1 = subst(yQ,'w,wp1), x2 = subst(xQ,'w,wp2), y2 = subst(yQ,'w,wp2));
      if(y1 == 0 || y2 == 0, ok = 0; return([0,0]));
      my(s_1 = subst(sig_p_pol,'t,-x1/y1), s_2 = subst(sig_p_pol,'t,-x2/y2));
      if(s_1 == 0 || s_2 == 0, ok = 0; return([0,0]));
      my(u1 = s_1^(2*hK)/a1, u2 = s_2^(2*hK)/a2);
      if(valuation(u1, p) != 0 || valuation(u2, p) != 0, ok = 0; return([0,0]));
      [iwlog(u1)/(2*hK*m^2), iwlog(u2)/(2*hK*m^2)]
    );
    my(pa = (PK) ->
      my(hp = hl(elladd(EK, PK, Qm)), hm = hl(ellsub(EK, PK, Qm)));
      if(!ok, return(0));
      ((hp[1]-hp[2])-(hm[1]-hm[2]))/4
    );
    my(gK = vector(5, j, [Mod(gens[j][1], nf.pol), Mod(gens[j][2], nf.pol)]));
    my(vals = vector(5, j, pa(gK[j])));
    if(!ok, printf("  D=%d skipped (!ok)\n", D); next);
    my(R1 = elladd(EK, gK[1], Qm), qe = hl(ellmul(EK, R1, 2)) - 4*hl(R1), be = pa(elladd(EK, gK[1], gK[2])) - (vals[1]+vals[2]));
    my(va = vecmin(vector(5, j, padic_val_safe(vals[j], p))));
    my(qv = min(padic_val_safe(qe[1], p), padic_val_safe(qe[2], p)), bv = padic_val_safe(be, p));
    my(av = vector(5, j, lift(Mod(truncate(vals[j]/p^va + O(p^2)), M))));
    printf("  D=%-4d (h=%d, va=%d, q=%d, b=%d): H_K=%Ps\n", D, hK, va, qv, bv, av);
    if(qv >= 8 && bv >= 8, planes = concat(planes, [[D, hK, av]]));
  );
  if(#planes == 5,
    my(all6 = concat([sv], vector(5, i, planes[i][3])));
    my(names = ["12345","s2345","s1345","s1245","s1235","s1234"]);
    my(ds = vector(6, skip, my(rows = select(i -> i != skip, [1,2,3,4,5,6])); matdet(matrix(5, 5, r, c, all6[rows[r]][c]))));
    my(vs = vector(6, k, padic_val_safe(ds[k], p)));
    printf("SIMPLEX5 19047851a1 p=%d M=%d D=%Ps\n  v_%d=%Ps | dets=%Ps\n", p, M, vector(5, i, planes[i][1]), p, vs, ds);
    if(vs == [0,0,0,0,0,0],
      for(skip = 1, 6,
        my(rows = select(i -> i != skip, [1,2,3,4,5,6]));
        my(matM = matrix(5, 5, r, c, all6[rows[r]][c]));
        my(dM = matdet(matM));
        my(matU = lift(Mod(matadjoint(matM), M) * Mod(dM, M)^(-1)));
        my(matQ = (matU * matM - matid(5)) / M);
        printf("  BEZ5 %s\n    M=%Ps\n    U=%Ps\n    Q=%Ps\n", names[skip], matM, matU, matQ);
      );
      return(1);
    );
  );
  0;
};

main() = {
  my(E = ellinit([0, 0, 1, -79, 342]), N = 19047851);
  my(gens = [[-10,11],[-8,21],[-7,23],[-6,24],[-3,23]]);
  my(tw = find_rank5_twists(E, N, 320, 8, 10^14, 18));
  printf("Total small twists found: %d\n", #tw);
  my(tried = 0);
  forprime(p = 5, 100,
    if(E.disc % p == 0, next);
    my(ap = ellap(E, p));
    if(ap % p == 0 || Mod(ap, p) == 1, next);
    my(spl = select(t -> kronecker(t[1], p) == 1, tw));
    if(#spl >= 5,
      tried++;
      if(eval_prime_simplex5(E, gens, p, ap, spl), break);
      if(tried >= 4, break);
    );
  );
};

main();
quit;
