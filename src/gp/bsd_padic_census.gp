/*
 * bsd_padic_census.gp
 * Non-CM Higher-Rank p-adic BSD & Regulator Census (PARI/GP >= 2.15)
 * Extends Banwait (arXiv:2609.08431) to non-CM rank >= 2 curves using
 * Burungale-Castella-Skinner (arXiv:2405.00270) + Schneider p-adic BSD.
 *
 * Usage:
 *   gp -q -s 128M bsd_padic_census.gp
 */

default(parisizemax, 1024M);

scan_noncm_curve(label, B_reg = 200, B_bsd = 19) =
{
  my(E = ellinit(label));
  my(S = ellgenerators(E));
  my(red = ellglobalred(E));
  my(N = red[1], tam = red[3], r = #S);
  my(tors = elltors(E)[1]);
  my(n_ord = 0, n_cert = 0);
  my(ss = List(), anom = List(), irreg = List(), certs = List());

  print("================================================================");
  print("Curve: ", label, " | N=", N, " | disc=", E.disc, " | rank=", r,
        " | tors=", tors, " | Tamagawa=", tam);
  print("Generators: ", S);
  print("----------------------------------------------------------------");

  forprime(p = 5, B_reg,
    if(N % p == 0, next);
    my(ap = ellap(E, p));
    if(ap % p == 0,
      listput(ss, p);
      next
    );
    n_ord++;
    my(is_anom = ((ap - 1) % p == 0));
    if(is_anom, listput(anom, p));

    my(prec_reg = if(is_anom, 5, 4));
    my(reg = ellpadicregulator(E, p, prec_reg, S));
    my(vreg = valuation(reg, p));
    my(vnorm = vreg - r);
    if(!is_anom && vnorm > 0,
      listput(irreg, [p, vnorm]);
      print("  [IRREGULAR REG] p=", p, " ap=", ap, " v_p(Reg)=", vreg,
            " (v_p(Reg/p^r)=", vnorm, ")");
    );

    if(p <= B_bsd && !is_anom,
      my(prec_bsd = if(vnorm > 0, 2, 1));
      my(res = ellpadicbsd(E, p, prec_bsd));
      my(vlp = valuation(res[2], p));
      my(ratio = res[2] / reg);
      my(vsha = valuation(ratio, p));
      my(shmp = lift(Mod(truncate(ratio), p)));
      if(vsha == 0, n_cert++);
      listput(certs, [p, ap, res[1], vlp, vreg, vsha, shmp]);
      print("  [CERT] p=", p, " ap=", ap, " r_p=", res[1],
            " v_p(Lp)=", vlp, " v_p(Reg)=", vreg,
            " v_p(Sha)=", vsha, " ratio_mod_p=", shmp);
    );
  );

  print("SUMMARY ", label, ": ordinary(p<=", B_reg, ")=", n_ord,
        " | certified_Sha_p_trivial(p<=", B_bsd, ")=", n_cert,
        " | supersingular=", Vec(ss),
        " | anomalous=", Vec(anom),
        " | irregular_reg=", Vec(irreg));
  return(Vec(certs));
}

scan_noncm_curve("389a1", 200, 19);
scan_noncm_curve("433a1", 200, 13);
scan_noncm_curve("446d1", 200, 13);
scan_noncm_curve("5077a1", 200, 5);
quit;
