/* ============================================================================
 * ag1_wave3_global_denom_factor.gp
 * ============================================================================
 * Track 1 of BSD Wave 3:
 *   Exact ideal factorization of the global denominator generator
 *     alpha(m(P_j ± Q_K)) = pi_1^{e_1} * pi_2^{e_2} * beta
 *   where p = p1 * p2 splits in K = Q(sqrt(D)), p1^h(K) = (pi_1),
 *   p2^h(K) = (pi_2) = (conj(pi_1)), and beta is coprime to p!
 *   Directly tests whether the O(p) term p * rho_p(K) * delta_j in
 *   pa(P_j) = L_form(P_j) + L_glob(P_j) comes EXACTLY from:
 *     delta_j = (v_{p1}(denom(m(P_j+Q))) - v_{p2}(denom(m(P_j+Q))))
 *             - (v_{p1}(denom(m(P_j-Q))) - v_{p2}(denom(m(P_j-Q))))
 *   vs the coprime factor beta (checking v_p(iwlog(beta_1/beta_2) / h(K)))!
 *
 * Proof Gate: لم أثبت المسألة — Mechanism verification & exact decomposition.
 * ============================================================================ */

default(parisizemax, 1024000000);
default(realprecision, 38);
default(seriesprecision, 35);

padic_val_safe(x, p) = if(type(x)=="t_INT" && x==0, 999, valuation(x, p));

lll_gen_ideal(nf, D, id_p) = {
  my(e1 = lift(nfbasistoalg(nf, id_p[,1])), e2 = lift(nfbasistoalg(nf, id_p[,2])));
  my(a1 = polcoeff(e1, 0, 'w), b1 = polcoeff(e1, 1, 'w));
  my(a2 = polcoeff(e2, 0, 'w), b2 = polcoeff(e2, 1, 'w));
  my(kD = (1 - D) / 4);
  my(G11 = 2*(a1^2+a1*b1+kD*b1^2), G22 = 2*(a2^2+a2*b2+kD*b2^2), G12 = 2*a1*a2+(a1*b2+a2*b1)+2*kD*b1*b2);
  my(U = qflllgram([G11, G12; G12, G22]), alpha = U[1,1]*e1 + U[2,1]*e2);
  my(c0 = polcoeff(alpha, 0, 'w), c1 = polcoeff(alpha, 1, 'w));
  [alpha, c0^2 + c0*c1 + kD*c1^2 == idealnorm(nf, id_p)];
};

analyze_case(lbl, p, D) = {
  my(E = ellinit(lbl), gens = ellgenerators(E));
  my(kD = (1 - D)/4, pol = 'w^2 - 'w + kD, nf = nfinit(pol));
  my(hK = quadclassunit(D)[1]);
  my(chg, ED = ellminimalmodel(ellinit([0, D*E.b2, 0, 8*D^2*E.b4, 16*D^3*E.b6]), &chg));
  my(rk = ellrank(ED));
  if(#rk[4] < 1 || rk[1] != 1 || rk[2] != 1, return(0));
  my(gr = ellchangepointinv(rk[4][1], chg));
  my(xQ0 = gr[1]/(4*D), yQ0 = (gr[2]/(8*D^2))*(2*'w-1) - (E.a1*xQ0+E.a3)/2);
  my(EK = ellinit(E[1..5], nf), Qm = [Mod(xQ0, nf.pol), Mod(yQ0, nf.pol)]);
  my(m = ellcard(ellinit(E[1..5], Mod(1, p))), n_pad = 26 + 4*hK);
  my(rt = factorpadic(pol, p, n_pad+4)[,1]);
  my(wp1 = -polcoeff(rt[1], 0, 'w), wp2 = -polcoeff(rt[2], 0, 'w));
  my(pr = idealprimedec(nf, p));
  /* Orient p1 so that wp1 is the uniformizer of p1 (v_p(subst(elt, w, wp1)) > 0 for elt in p1) */
  my(p1 = pr[1], p2 = pr[2]);
  my(p1_gen = lift(nfbasistoalg(nf, p1.gen[2])));
  if(valuation(subst(p1_gen, 'w, wp1), p) == 0,
    my(tmp = p1); p1 = p2; p2 = tmp;
  );
  my(gp1 = lll_gen_ideal(nf, D, idealpow(nf, p1, hK))[1]);
  my(gp2 = lll_gen_ideal(nf, D, idealpow(nf, p2, hK))[1]);
  /* pi1 has v_{p1}(pi1) = hK, v_{p2}(pi1) = 0; embed pi1 at wp2 => u2 = sigma(pi1) in Z_p^x */
  my(u2_pi1 = subst(gp1, 'w, wp2));
  my(iwlog = (u) -> log(u^(p-1))/(p-1));
  my(rho = iwlog(u2_pi1) / hK);
  my(v_rho = padic_val_safe(rho, p));

  /* Measure v_p1, v_p2 of denom(x(mR)), and extract coprime part beta of denom^hK */
  my(info_pt = (R) ->
    my(Q = ellmul(EK, R, m));
    if(Q == [0], return([0,0,0,0]));
    my(xQ = lift(Q[1]), b = lcm(denominator(polcoeff(xQ,0,'w)), denominator(polcoeff(xQ,1,'w))));
    my(id_d2 = idealdiv(nf, b, idealadd(nf, b*xQ, b)));
    my(e1 = idealval(nf, id_d2, p1), e2 = idealval(nf, id_d2, p2));
    /* Coprime ideal id_cop = id_d2 / (p1^e1 * p2^e2) */
    my(id_cop = idealdiv(nf, id_d2, idealmul(nf, idealpow(nf, p1, e1), idealpow(nf, p2, e2))));
    my(beta = lll_gen_ideal(nf, D, idealpow(nf, id_cop, hK))[1]);
    my(b1 = subst(beta, 'w, wp1), b2 = subst(beta, 'w, wp2));
    my(lcop = iwlog(b2 / b1) / hK);
    /* Wait: alpha = pi1^e1 * pi2^e2 * beta, so iwlog(a2/a1)/h = (e1 - e2)*rho + lcop! (since iwlog(sigma(pi2)/pi2) = -iwlog(sigma(pi1)/pi1) = -iwlog(u2_pi1)!) */
    [e1, e2, e1 - e2, lcop]
  );

  my(gK = vector(2, j, [Mod(gens[j][1], nf.pol), Mod(gens[j][2], nf.pol)]));
  my(s2 = ellpadics2(E, p, n_pad), z_ser = ellformallog(E, 35, 't));
  my(sig_alg = subst(ellsigma(E), 'x, z_ser));
  my(sig_p_pol = Pol(truncate('t * exp(log(sig_alg/'t) + ((-s2+E.b2/12)/2)*z_ser^2)), 't));
  my(z_s = Pol(z_ser, 't));
  my(sv = vector(2, j, my(Q=ellmul(E, gens[j], m)); subst(z_s,'t,-Q[1]/Q[2]+O(p^16))/m));
  my(vl = min(padic_val_safe(sv[1],p), padic_val_safe(sv[2],p)));
  sv = sv / p^vl;

  my(ip1 = info_pt(elladd(EK, gK[1], Qm)), im1 = info_pt(ellsub(EK, gK[1], Qm)));
  my(ip2 = info_pt(elladd(EK, gK[2], Qm)), im2 = info_pt(ellsub(EK, gK[2], Qm)));
  my(iq  = info_pt(Qm));
  my(del1 = ip1[3] - im1[3], del2 = ip2[3] - im2[3]);
  my(lc1 = (ip1[4] - im1[4])/(4*m^2), lc2 = (ip2[4] - im2[4])/(4*m^2));
  /* Exact decomposition of L_glob = L_pi + L_cop where L_pi(P_j) = -(del_j)/(4*m^2) * rho! */
  /* Wait: verify sign by checking against raw alpha! */
  my(lpi1 = (del1/(4*m^2))*rho, lpi2 = (del2/(4*m^2))*rho);
  my(det_pi = sv[1]*lpi2 - sv[2]*lpi1);
  my(det_cop = sv[1]*lc2 - sv[2]*lc1);
  my(d_comb = sv[1]*del2 - sv[2]*del1);
  /* Compute L_form directly */
  my(hf = (R) -> my(Q=ellmul(EK,R,m), xQ=lift(Q[1]), yQ=lift(Q[2]));
    my(s_1=subst(sig_p_pol,'t,-subst(xQ,'w,wp1)/subst(yQ,'w,wp1)));
    my(s_2=subst(sig_p_pol,'t,-subst(xQ,'w,wp2)/subst(yQ,'w,wp2)));
    my(v1=valuation(s_1,p), v2=valuation(s_2,p));
    [iwlog(s_1/p^v1)/m^2, iwlog(s_2/p^v2)/m^2, v1, v2]);
  my(paf = (PK) -> my(hp=hf(elladd(EK,PK,Qm)), hm=hf(ellsub(EK,PK,Qm))); ((hp[1]-hp[2])-(hm[1]-hm[2]))/4);
  my(lf1 = paf(gK[1]), lf2 = paf(gK[2]));
  /* Reconstructed total: tot_j = lf_j + lpi_j + lc_j (note check sign of lpi vs -lpi!) */
  my(dt_plus = sv[1]*(lf2+lpi2+lc2) - sv[2]*(lf1+lpi1+lc1));
  my(dt_minus = sv[1]*(lf2-lpi2+lc2) - sv[2]*(lf1-lpi1+lc1));
  my(v_fc = padic_val_safe(sv[1]*(lf2+lc2) - sv[2]*(lf1+lc1), p));
  my(d_comb_m = lift(Mod(truncate(d_comb + O(p^2)), p^2)));
  printf("%-6s p=%d D=%-4d h=%-2d vrho=%d | Q:(%d,%d) P1±:(%d,%d)/(%d,%d) P2±:(%d,%d)/(%d,%d) | del=(%2d,%2d) d_s=%2d(v%d) | v(fc)=%d v(det+)=%d v(det-)=%d v(lpi)=%d\n",
    lbl, p, D, hK, v_rho, iq[1], iq[2], ip1[1], ip1[2], im1[1], im1[2], ip2[1], ip2[2], im2[1], im2[2],
    del1, del2, d_comb_m, padic_val_safe(d_comb, p), v_fc, padic_val_safe(dt_plus,p), padic_val_safe(dt_minus,p), padic_val_safe(det_pi,p));
};

main() = {
  print("=== TRACK 1 (WAVE 3): EXACT pi_1^{e_1} * pi_2^{e_2} * beta DECOMPOSITION ===");
  my(jobs = [
    ["446d1",5,-19],["446d1",5,-71],["446d1",5,-79],["446d1",5,-131],["446d1",5,-139],["446d1",5,-151],["446d1",5,-179],
    ["681c1",5,-19],["681c1",5,-79],["681c1",5,-119],["681c1",5,-179],
    ["643a1",3,-35],["643a1",3,-47],["643a1",3,-59],["643a1",3,-71],
    ["389a1",3,-11],["389a1",3,-35]
  ]);
  for(i = 1, #jobs, analyze_case(jobs[i][1], jobs[i][2], jobs[i][3]));
  print("=== DONE ===");
};
main();
quit;
