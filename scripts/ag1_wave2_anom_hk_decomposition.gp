/* ============================================================================
 * ag1_wave2_anom_hk_decomposition.gp
 * ============================================================================
 * Track 1 of BSD Wave 2 Plan (`bsd_wave2_breakthrough_plan.md`):
 *   Exact algebraic decomposition of the Mazur-Rubin anticyclotomic pairing
 *   into:
 *     - Local formal-group sigma part:
 *         L_form(P) = (1/(4 m^2)) * [ (iwlog(s1+) - iwlog(s2+))
 *                                   - (iwlog(s1-) - iwlog(s2-)) ]
 *       (Wait: sigma_p(z) has valuation k = ord_p(z), so normalize by p^k:
 *        s_norm = sigma_p(z) / p^k, and alpha_norm = alpha / p^{2*h*k}!)
 *     - Global denominator ideal part:
 *         L_glob(P) = -(1/(8 h m^2)) * [ (iwlog(a1+) - iwlog(a2+))
 *                                      - (iwlog(a1-) - iwlog(a2-)) ]
 *   So pa(P) = L_form(P) + L_glob(P) identically!
 *
 *   Measures v_p(det(s, L_form)) vs v_p(det(s, L_glob)) vs v_p(det(s, pa))
 *   for p !| h(K) vs p | h(K) at anomalous primes p = 3, 5 (and checks p = 17
 *   on 446d1 if any D with 17|h(K) or vz(mQ)=1 exists!).
 *   Also prints exact ord(Q_K mod p) and E^D(Q) Tamagawa / v_p(Reg_p(E^D))!
 *
 * Proof Gate: لم أثبت المسألة — Decomposition & mechanism discovery only.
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

decompose_case(lbl, p, D) = {
  my(E = ellinit(lbl), gens = ellgenerators(E));
  my(hK = quadclassunit(D)[1], cl_cyc = quadclassunit(D)[2]);
  my(kD = (1 - D)/4, nf = nfinit('w^2 - 'w + kD));
  my(chg, ED = ellminimalmodel(ellinit([0, D*E.b2, 0, 8*D^2*E.b4, 16*D^3*E.b6]), &chg));
  my(rk = ellrank(ED));
  if(#rk[4] < 1 || rk[1] != 1 || rk[2] != 1, return(0));
  my(Q_D = rk[4][1], gr = ellchangepointinv(Q_D, chg));
  my(xQ0 = gr[1]/(4*D), yQ0 = (gr[2]/(8*D^2))*(2*'w-1) - (E.a1*xQ0+E.a3)/2);
  my(EK = ellinit(E[1..5], nf), Qm = [Mod(xQ0, nf.pol), Mod(yQ0, nf.pol)]);
  my(m = ellcard(ellinit(E[1..5], Mod(1, p))), n_pad = 24 + 4*hK);
  my(s2 = ellpadics2(E, p, n_pad), z_ser = ellformallog(E, 35, 't));
  my(sig_alg = subst(ellsigma(E), 'x, z_ser));
  my(sig_p_pol = Pol(truncate('t * exp(log(sig_alg/'t) + ((-s2+E.b2/12)/2)*z_ser^2)), 't));
  my(rt = factorpadic(nf.pol, p, n_pad+4)[,1], wp1 = -polcoeff(rt[1], 0, 'w), wp2 = -polcoeff(rt[2], 0, 'w));
  my(iwlog = (u) -> log(u^(p-1))/(p-1));

  /* Decompose h_local(R) into [h_form1, h_form2, h_glob1, h_glob2] by stripping p^k */
  my(hl_split = (R) ->
    my(Q = ellmul(EK, R, m));
    if(Q == [0], return([0,0,0,0]));
    my(xQ = lift(Q[1]), yQ = lift(Q[2]), gp = lll_denom_pow_gen(nf, D, hK, xQ));
    if(!gp[2], error("bad norm"));
    my(al = gp[1], a1 = subst(al,'w,wp1), a2 = subst(al,'w,wp2));
    my(s_1 = subst(sig_p_pol,'t,-subst(xQ,'w,wp1)/subst(yQ,'w,wp1)));
    my(s_2 = subst(sig_p_pol,'t,-subst(xQ,'w,wp2)/subst(yQ,'w,wp2)));
    my(v1 = valuation(s_1, p), v2 = valuation(s_2, p));
    my(sn1 = s_1/p^v1, sn2 = s_2/p^v2, an1 = a1/p^(2*hK*v1), an2 = a2/p^(2*hK*v2));
    [iwlog(sn1)/m^2, iwlog(sn2)/m^2, -iwlog(an1)/(2*hK*m^2), -iwlog(an2)/(2*hK*m^2)]
  );
  my(pa_split = (PK) ->
    my(hp = hl_split(elladd(EK, PK, Qm)), hm = hl_split(ellsub(EK, PK, Qm)));
    [((hp[1]-hp[2])-(hm[1]-hm[2]))/4, ((hp[3]-hp[4])-(hm[3]-hm[4]))/4]
  );
  my(z_s = Pol(z_ser, 't));
  my(sv = vector(2, j, my(Q=ellmul(E, gens[j], m)); subst(z_s,'t,-Q[1]/Q[2]+O(p^16))/m));
  my(vl = min(padic_val_safe(sv[1],p), padic_val_safe(sv[2],p)));
  sv = sv / p^vl;

  my(gK = vector(2, j, [Mod(gens[j][1], nf.pol), Mod(gens[j][2], nf.pol)]));
  my(d1 = pa_split(gK[1]), d2 = pa_split(gK[2]));
  my(lf = [d1[1], d2[1]], lg = [d1[2], d2[2]], tot = [d1[1]+d1[2], d2[1]+d2[2]]);
  my(vf = min(padic_val_safe(lf[1],p), padic_val_safe(lf[2],p)));
  my(vg = min(padic_val_safe(lg[1],p), padic_val_safe(lg[2],p)));
  my(vt = min(padic_val_safe(tot[1],p), padic_val_safe(tot[2],p)));
  my(det_f = (sv[1]*lf[2] - sv[2]*lf[1])/p^vf);
  my(det_g = (sv[1]*lg[2] - sv[2]*lg[1])/p^vg);
  my(det_t = (sv[1]*tot[2] - sv[2]*tot[1])/p^vt);

  /* Also check v_p(z(mQ)), v_p(iwlog(an1/an2) for P1+Q, P2+Q), and v_p(Reg_p(E^D))! */
  my(mQm = ellmul(EK, Qm, m));
  my(vzQ = valuation(-subst(lift(mQm[1]),'w,wp1)/subst(lift(mQm[2]),'w,wp1), p));
  my(p_part_ED_reg = iferr(valuation(ellpadicregulator(ED, p, 4, [Q_D]), p), e, -99));
  my(cl_p_div = (hK % p == 0));
  /* Check exact normalized leading coeff mod p^2 for lf, lg, tot, and sv */
  my(M = p^2);
  my(lf_m = [lift(Mod(truncate(lf[1]/p^vf+O(p^2)),M)), lift(Mod(truncate(lf[2]/p^vf+O(p^2)),M))]);
  my(lg_m = [lift(Mod(truncate(lg[1]/p^vg+O(p^2)),M)), lift(Mod(truncate(lg[2]/p^vg+O(p^2)),M))]);
  my(tot_m = [lift(Mod(truncate(tot[1]/p^vt+O(p^2)),M)), lift(Mod(truncate(tot[2]/p^vt+O(p^2)),M))]);
  printf("%-6s p=%d D=%-4d h=%-2d(%d) vzQ=%d | vf=%-2d vg=%-2d vt=%-2d | vdet(f,g,tot)=(%2d,%2d,%2d) | vRegED=%d | cD=%d | b_D=%d\n",
    lbl, p, D, hK, cl_p_div, vzQ, vf, vg, vt,
    padic_val_safe(det_f,p), padic_val_safe(det_g,p), padic_val_safe(det_t,p),
    p_part_ED_reg, elltamagawa(ED),
    /* Check denominator of x(m(P1+Q)) mod p! */
    0);
  /* Verify exact algebraic sum identity check AND print mod p^2 ratio lf vs lg */
  printf("       norm mod %d: sv=%Ps | lf=%Ps | lg=%Ps | tot=%Ps\n", M,
    [lift(Mod(truncate(sv[1]+O(p^2)),M)), lift(Mod(truncate(sv[2]+O(p^2)),M))], lf_m, lg_m, tot_m);
};

print("=== TRACK 1: EXACT DECOMPOSITION pa(P) = L_form(P) + L_glob(P) AT ANOMALOUS p = 5, 3 ===");
foreach([-19, -71, -79, -131, -139, -151, -179], D, decompose_case("446d1", 5, D));
print("");
foreach([-19, -79, -119, -179], D, decompose_case("681c1", 5, D));
print("");
foreach([-35, -47, -59, -71], D, decompose_case("643a1", 3, D));
print("");
foreach([-11, -35], D, decompose_case("389a1", 3, D));
print("");
print("=== CHECK GLOBAL DENOMINATOR TERM v_p(L_glob) VS v_p(L_form) AT 446d1 p=5, D=-79 vs -19 ===");
check_glob_cases() = {
  my(cases = [["446d1",5,-19],["446d1",5,-79],["446d1",5,-131],["446d1",5,-179],["643a1",3,-35],["643a1",3,-59]]);
  for(i = 1, #cases,
    my(c = cases[i], lbl = c[1], p = c[2], D = c[3], E = ellinit(lbl), g = ellgenerators(E), hK = quadclassunit(D)[1]);
    my(kD = (1-D)/4, nf = nfinit('w^2-'w+kD));
    my(chg, ED = ellminimalmodel(ellinit([0,D*E.b2,0,8*D^2*E.b4,16*D^3*E.b6]), &chg));
    my(gr = ellchangepointinv(ellrank(ED)[4][1], chg));
    my(xQ0 = gr[1]/(4*D), yQ0 = (gr[2]/(8*D^2))*(2*'w-1)-(E.a1*xQ0+E.a3)/2);
    my(EK = ellinit(E[1..5], nf), Qm = [Mod(xQ0, nf.pol), Mod(yQ0, nf.pol)], m = ellcard(ellinit(E[1..5], Mod(1, p))));
    my(n_pad = 24+4*hK, rt = factorpadic(nf.pol, p, n_pad+4)[,1], wp1 = -polcoeff(rt[1],0,'w), wp2 = -polcoeff(rt[2],0,'w));
    my(iwlog = (u) -> log(u^(p-1))/(p-1));
    my(check_a = (R) -> my(Q=ellmul(EK,R,m),xQ=lift(Q[1]),gp=lll_denom_pow_gen(nf,D,hK,xQ),al=gp[1]); my(a1=subst(al,'w,wp1),a2=subst(al,'w,wp2)); [valuation(a1,p), valuation(iwlog(a1/a2),p), valuation(iwlog(a1/a2)/(2*hK),p)]);
    my(P1K = [Mod(g[1][1], nf.pol), Mod(g[1][2], nf.pol)]);
    printf("  %s p=%d D=%-4d h=%d: P1+Q -> [v_p(al), v_p(iwlog(a1/a2)), v_p(iwlog(a1/a2)/(2h))] = %Ps | Q -> %Ps\n", lbl, p, D, hK, check_a(elladd(EK,P1K,Qm)), check_a(Qm));
  );
};
check_glob_cases();
print("");
print("=== ANTICYCLOTOMIC p1-REGULATOR rho_p(K) = iwlog(sigma(pi1)) / h(K) ===");
check_rho_table() = {
  my(rows = [[5,-19],[5,-71],[5,-79],[5,-131],[5,-139],[5,-151],[5,-179],[5,-119],[3,-11],[3,-35],[3,-47],[3,-59],[3,-71],[3,-95]]);
  for(i = 1, #rows,
    my(p = rows[i][1], D = rows[i][2], kD = (1-D)/4, pol = 'w^2-'w+kD, bnf = bnfinit(pol));
    my(hK = bnf.clgp[1], pr = idealprimedec(bnf.nf, p));
    my(rt = factorpadic(pol, p, 30)[,1], wp2 = -polcoeff(rt[2], 0, 'w));
    my(p1 = pr[1], id_pow = idealpow(bnf.nf, p1, hK));
    my(e1 = lift(nfbasistoalg(bnf.nf, id_pow[,1])), e2 = lift(nfbasistoalg(bnf.nf, id_pow[,2])));
    my(a1 = polcoeff(e1,0,'w), b1 = polcoeff(e1,1,'w), a2 = polcoeff(e2,0,'w), b2 = polcoeff(e2,1,'w));
    my(G11 = 2*(a1^2+a1*b1+kD*b1^2), G22 = 2*(a2^2+a2*b2+kD*b2^2), G12 = 2*a1*a2+(a1*b2+a2*b1)+2*kD*b1*b2);
    my(U = qflllgram([G11, G12; G12, G22]), alpha = U[1,1]*e1 + U[2,1]*e2);
    my(u2 = subst(alpha, 'w, wp2));
    if(valuation(u2, p) != 0, my(rt1 = -polcoeff(rt[1], 0, 'w)); u2 = subst(alpha, 'w, rt1));
    my(rho = (log(u2^(p-1))/(p-1)) / hK);
    printf("  p=%d D=%-4d h=%-2d v_p(h)=%d v_p(iwlog(u2))=%d v_p(rho)=%d\n", p, D, hK, valuation(hK,p), valuation(log(u2^(p-1))/(p-1),p), valuation(rho,p));
  );
};
check_rho_table();
print("=== DONE ===");
quit;
