/* ==========================================================================
   rank3_strong_bsd_atlas.gp
   --------------------------------------------------------------------------
   Author: Mus'ab Banat (Independent Researcher, ORCID 0000-0001-9132-3849)
   Phase IX Track 1 — Rank-3 Strong BSD Atlas & Multi-Rank Benchmark Ledger

   Computes:
     [1] Exact Archimedean Strong BSD ledger (N, disc_sgn, c_inf, r, Tam,
         tors, omega_1, Omega_R, Reg_E, L^(r)(E,1)/r!, #Sha_an, sat_check)
         for:
           - All 20 optimal Rank-3 curves over Q (5077a1 .. 25451a1)
           - Minimal Rank-4 curve 234446a1  ([1, -1, 0, -79, 289])
           - Minimal Rank-5 curve 19047851a1 ([0, 0, 1, -79, 342])
           - Minimal Cremona Rank-2 #Sha=4 curves (194040co6, 194766c4, 226005g3)
         Conventions:
           - c_inf = 2 if disc(E) > 0, else 1.
           - omega_1 = E.omega[1] (least positive real period).
           - Omega_R = c_inf * omega_1 (Neron real period int_{E(R)} |omega|).
           - Tam = prod_p c_p = ellglobalred(E)[3] (note: elltamagawa(E) = c_inf * Tam).
           - #Sha_an = (L^(r)(E,1)/r!) / (Omega_R * Reg_E * Tam / tors^2).
     [2] Good ordinary p-adic regulator valuations (p = 5, 7, 11, 13) across
         all 20 optimal Rank-3 curves (80 (E,p) pairs), flagging:
           - ANOMALOUS: p | #E(F_p) = p + 1 - a_p  (i.e. a_p == 1 mod p)
           - IRREGULAR: good ordinary non-anomalous with v_p(Reg_p) > 3
           - Also flagging any pair with v_p(Reg_p) > 3 regardless of anomaly
         Plus p = 5, 7, 11, 13 valuations on 234446a1 (r=4) and 19047851a1 (r=5).
   ========================================================================== */

default(realprecision, 38);
default(parisizemax, 1024M);

print_bsd_row(lbl, E, gens, force_r = -1) = {
  my(red = ellglobalred(E),
     N = red[1],
     Tam = red[3],
     tors_info = elltors(E),
     tors = tors_info[1],
     c_inf = if(E.disc > 0, 2, 1),
     dsgn = if(E.disc > 0, "+", "-"),
     w1 = E.omega[1],
     OmR = c_inf * w1,
     rn = ellrootno(E),
     r, Lr_fact, ar_str, reg, bsd_rhs, sha_an, on_c, sat_info, sat_ok);

  on_c = vecmin([ellisoncurve(E, P) | P <- gens]);
  if(!on_c, error(Str("Point not on curve ", lbl)));

  if(force_r >= 0,
    r = force_r;
    Lr_fact = ellL1(E, r) / r!;
    ar_str = Str("L(", r, ")=", r);
  ,
    my(ar = ellanalyticrank(E));
    r = ar[1];
    Lr_fact = ar[2] / r!;
    ar_str = Str(r);
  );

  if(r != #gens,
    printf("  WARNING %s: analytic rank %d != #gens %d\n", lbl, r, #gens);
  );

  sat_info = ellsaturation(E, gens, 100);
  sat_ok = (matdet(ellheightmatrix(E, sat_info)) / matdet(ellheightmatrix(E, gens)) > 0.999999);
  reg = matdet(ellheightmatrix(E, gens));
  bsd_rhs = OmR * reg * Tam / tors^2;
  sha_an = Lr_fact / bsd_rhs;

  printf("  %-11s | %8d | %s(%d) | %d | %3d | %4d | %12.9f | %12.9f | %12.9f | %12.9f | %12.10f | %+2d | %d\n",
         lbl, N, dsgn, c_inf, r, Tam, tors, w1, OmR, reg, Lr_fact, sha_an, rn, sat_ok);

  return([lbl, N, dsgn, r, Tam, tors, OmR, reg, Lr_fact, sha_an, rn, sat_ok]);
}

padic_reg_safe(E, p, gens, r_expected) = {
  my(prec = 8, rp, vr);
  rp = ellpadicregulator(E, p, prec, gens);
  vr = valuation(rp, p);
  if(rp == 0 || vr >= prec - 1,
    prec = 14;
    rp = ellpadicregulator(E, p, prec, gens);
    vr = valuation(rp, p);
  );
  return([rp, vr, prec]);
}

{
  t_start = getwalltime();
  printf("==============================================================================================================================================\n");
  printf(" PHASE IX TRACK 1 — RANK-3 STRONG BSD ATLAS & MULTI-RANK BENCHMARK LEDGER\n");
  printf(" PARI/GP %Ps | realprecision=%d\n", version(), default(realprecision));
  printf("==============================================================================================================================================\n");
  printf("  NOTE: c_inf=2 if disc>0 else 1; Omega_R = c_inf*omega_1; Tam = prod_p c_p = ellglobalred(E)[3] (elltamagawa = c_inf*Tam);\n");
  printf("        #Sha_an = (L^(r)(E,1)/r!) / (Omega_R * Reg_E * Tam / tors^2); rn = ellrootno(E); sat = ellsaturation(E,gens,100) unchanged.\n\n");

  /* Collect first 20 optimal Rank-3 curves from Cremona database */
  r3_list = List();
  forell(c, 5077, 60000,
    if(#c[3] == 3 && ellconvertname(c[1])[3] == 1,
      listput(r3_list, c);
      if(#r3_list >= 20, break);
    )
  );
  printf("  Collected %d optimal Rank-3 curves (%s .. %s).\n\n",
         #r3_list, r3_list[1][1], r3_list[#r3_list][1]);

  printf("==============================================================================================================================================\n");
  printf(" [1A] ARCHIMEDEAN STRONG BSD LEDGER — 20 OPTIMAL RANK-3 CURVES (5077a1 .. %s)\n", r3_list[#r3_list][1]);
  printf("==============================================================================================================================================\n");
  printf("  %-11s | %8s | %4s | %s | %3s | %4s | %12s | %12s | %12s | %12s | %12s | %2s | %s\n",
         "Label", "N", "sgn", "r", "Tam", "tors", "omega_1", "Omega_R", "Reg_E", "L^(r)/r!", "#Sha_an", "rn", "sat");
  printf("  ------------+----------+------+---+-----+------+--------------+--------------+--------------+--------------+--------------+----+----\n");

  r3_sha_max_err = 0.0;
  r3_sha_nontriv = 0;
  for(i = 1, #r3_list,
    my(c = r3_list[i], E = ellinit(c[2]), row, err);
    row = print_bsd_row(c[1], E, c[3]);
    err = abs(row[10] - round(row[10]));
    if(err > r3_sha_max_err, r3_sha_max_err = err);
    if(round(row[10]) != 1, r3_sha_nontriv++);
  );
  printf("\n  SUMMARY [1A]: %d/20 optimal Rank-3 curves checked | #Sha_an != 1 count = %d | max |#Sha_an - round(#Sha_an)| = %.3e\n",
         #r3_list, r3_sha_nontriv, r3_sha_max_err);

  printf("\n  Exact Weierstrass models and generators for the 20 optimal Rank-3 curves:\n");
  for(i = 1, #r3_list,
    my(c = r3_list[i]);
    printf("    #%02d %-8s : ainv=%-24Ps gens=%Ps\n", i, c[1], c[2], c[3]);
  );

  printf("\n==============================================================================================================================================\n");
  printf(" [1B] ARCHIMEDEAN STRONG BSD LEDGER — RANK 4, RANK 5, AND RANK-2 #Sha=4 BENCHMARKS\n");
  printf("==============================================================================================================================================\n");
  printf("  %-11s | %8s | %4s | %s | %3s | %4s | %12s | %12s | %12s | %12s | %12s | %2s | %s\n",
         "Label", "N", "sgn", "r", "Tam", "tors", "omega_1", "Omega_R", "Reg_E", "L^(r)/r!", "#Sha_an", "rn", "sat");
  printf("  ------------+----------+------+---+-----+------+--------------+--------------+--------------+--------------+--------------+----+----\n");

  ainv4 = [1, -1, 0, -79, 289];
  gens4 = [[6, -1], [4, 3], [5, -2], [8, 7]];
  E4 = ellinit(ainv4);
  row4 = print_bsd_row("234446a1", E4, gens4);

  ainv5 = [0, 0, 1, -79, 342];
  gens5 = [[-10, 11], [-8, 21], [-7, 23], [-6, 24], [-3, 23]];
  E5 = ellinit(ainv5);
  row5 = print_bsd_row("19047851a1", E5, gens5, 5);
  printf("    (19047851a1 vanishing check: L'(E,1)=%.3e, L'''(E,1)=%.3e, L^(5)(E,1)=%.12f, disc=%d)\n",
         ellL1(E5, 1), ellL1(E5, 3), ellL1(E5, 5), E5.disc);

  sha4_specs = [["194040co6", 194040], ["194766c4", 194766], ["226005g3", 226005]];
  for(k = 1, #sha4_specs,
    my(lbl = sha4_specs[k][1], N = sha4_specs[k][2]);
    forell(c, N, N,
      if(c[1] == lbl,
        my(E = ellinit(c[2]), row = print_bsd_row(lbl, E, c[3]),
           nc = #ell2cover(E),
           dim2t = #[d | d <- elltors(E)[2], d % 2 == 0],
           dim_sha2 = nc - 2 - dim2t);
        printf("    (%s: ainv=%Ps | gens=%Ps | 2-Selmer=%d, dimE[2]=%d => dimSha[2]=%d, #Sha[2]=%d)\n",
               lbl, c[2], c[3], nc, dim2t, dim_sha2, 2^dim_sha2);
      );
    );
  );

  printf("\n==============================================================================================================================================\n");
  printf(" [2] SMALL GOOD ORDINARY p-ADIC REGULATOR VALUATIONS (p = 5, 7, 11, 13) — 20 OPTIMAL RANK-3 CURVES\n");
  printf("==============================================================================================================================================\n");
  printf("  Flag rules: ANOM = good ordinary & p | (p+1-a_p); IRREG = good ordinary & !ANOM & v_p(Reg_p) > 3; SS = p | a_p; BAD = p | N.\n\n");
  printf("  %-8s | %-22s | %-22s | %-22s | %-22s\n", "Label", "p=5 (ap,v,flag)", "p=7 (ap,v,flag)", "p=11 (ap,v,flag)", "p=13 (ap,v,flag)");
  printf("  ---------+------------------------+------------------------+------------------------+-----------------------\n");

  plist = [5, 7, 11, 13];
  n_pairs = 0; n_bad = 0; n_ss = 0; n_ord = 0; n_anom = 0; n_reg3 = 0; n_irreg = 0; n_lt3_nonanom = 0; n_gt3_any = 0;
  irreg_list = List();
  anom_list = List();
  gt3_anom_list = List();
  lt3_nonanom_list = List();

  for(i = 1, #r3_list,
    my(c = r3_list[i], lbl = c[1], E = ellinit(c[2]), N = ellglobalred(E)[1], gens = c[3], cells = vector(4));
    for(j = 1, 4,
      my(p = plist[j], ap, res, vr, is_anom, flag);
      n_pairs++;
      if(N % p == 0,
        n_bad++;
        cells[j] = "BAD (p|N)";
      ,
        ap = ellap(E, p);
        if(ap % p == 0,
          n_ss++;
          cells[j] = Str("ap=", ap, " SS");
        ,
          n_ord++;
          is_anom = ((p + 1 - ap) % p == 0);
          res = padic_reg_safe(E, p, gens, 3);
          vr = res[2];
          if(vr > 3, n_gt3_any++);
          if(is_anom,
            n_anom++;
            listput(anom_list, [lbl, p, ap, vr]);
            if(vr > 3,
              flag = "ANOM,v>3!";
              listput(gt3_anom_list, [lbl, p, ap, vr]);
            ,
              flag = "ANOM";
            );
          ,
            if(vr > 3,
              n_irreg++;
              flag = "IRREG!";
              listput(irreg_list, [lbl, p, ap, vr, res[1]]);
            ,
              if(vr < 3,
                n_lt3_nonanom++;
                flag = "v<3!";
                listput(lt3_nonanom_list, [lbl, p, ap, vr]);
              ,
                n_reg3++;
                flag = "REG";
              );
            );
          );
          cells[j] = Str("ap=", ap, " v=", vr, " ", flag);
        );
      );
    );
    printf("  %-8s | %-22s | %-22s | %-22s | %-22s\n", lbl, cells[1], cells[2], cells[3], cells[4]);
  );

  printf("\n  SUMMARY [2] (20 Rank-3 curves x 4 primes = %d pairs):\n", n_pairs);
  printf("    BAD=%d | SUPERSINGULAR=%d | GOOD ORDINARY=%d\n", n_bad, n_ss, n_ord);
  printf("    Among %d good ordinary pairs:\n", n_ord);
  printf("      ANOMALOUS (p | #E(F_p))          = %d\n", n_anom);
  printf("      NON-ANOMALOUS REGULAR (v_p == 3) = %d\n", n_reg3);
  printf("      NON-ANOMALOUS IRREGULAR (v_p > 3)= %d\n", n_irreg);
  printf("      NON-ANOMALOUS v_p < 3            = %d\n", n_lt3_nonanom);
  printf("      TOTAL with v_p(Reg_p) > 3 (any)  = %d\n", n_gt3_any);

  printf("\n  IRREGULAR PRIME DETAILS (non-anomalous good ordinary, v_p(Reg_p) > 3):\n");
  if(#irreg_list == 0,
    printf("    (none)\n");
  ,
    for(k = 1, #irreg_list,
      my(it = irreg_list[k]);
      printf("    %-8s p=%2d ap=%+3d v_p(Reg_p)=%d (excess=%+d) Reg_p=%Ps\n",
             it[1], it[2], it[3], it[4], it[4] - 3, it[5]);
    );
  );

  printf("\n  ANOMALOUS PRIME DETAILS (good ordinary, p | p+1-a_p):\n");
  if(#anom_list == 0,
    printf("    (none)\n");
  ,
    for(k = 1, #anom_list,
      my(it = anom_list[k]);
      printf("    %-8s p=%2d ap=%+3d #E(F_p)=%2d v_p(Reg_p)=%d%s\n",
             it[1], it[2], it[3], it[2] + 1 - it[3], it[4], if(it[4] > 3, " [v_p>3!]", ""));
    );
  );

  if(#lt3_nonanom_list > 0,
    printf("\n  NON-ANOMALOUS v_p < 3 DETAILS:\n");
    for(k = 1, #lt3_nonanom_list,
      my(it = lt3_nonanom_list[k]);
      printf("    %-8s p=%2d ap=%+3d v_p(Reg_p)=%d\n", it[1], it[2], it[3], it[4]);
    );
  );

  printf("\n  [2B] BONUS CONTEXT: p = 5, 7, 11, 13 REGULATOR VALUATIONS ON 234446a1 (r=4) AND 19047851a1 (r=5)\n");
  bm_list = [["234446a1", E4, gens4, 4], ["19047851a1", E5, gens5, 5]];
  for(m = 1, #bm_list,
    my(lbl = bm_list[m][1], E = bm_list[m][2], gs = bm_list[m][3], r = bm_list[m][4], N = ellglobalred(E)[1]);
    printf("    %-10s (r=%d, N=%d):\n", lbl, r, N);
    for(j = 1, 4,
      my(p = plist[j]);
      if(N % p == 0,
        printf("      p=%2d : BAD\n", p);
      ,
        my(ap = ellap(E, p));
        if(ap % p == 0,
          printf("      p=%2d : ap=%+3d SUPERSINGULAR\n", p, ap);
        ,
          my(is_anom = ((p + 1 - ap) % p == 0), res = padic_reg_safe(E, p, gs, r));
          printf("      p=%2d : ap=%+3d #E(F_p)=%2d %s v_p(Reg_p)=%d (v-r=%+d) Reg_p=%Ps\n",
                 p, ap, p + 1 - ap, if(is_anom, "ANOM", "ORD "), res[2], res[2] - r, res[1]);
        );
      );
    );
  );

  printf("\n  Total elapsed wall time: %.2f s\n", (getwalltime() - t_start) / 1000.);
  printf("==============================================================================================================================================\n");
}
quit;
