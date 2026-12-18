default(parisizemax, 1500M);

/* Gate 1: Surjective mod-p Galois representation witness finder (p >= 5)
   Given #ellisomat == 1 (no Borel), find witness primes (l1, l2, l3) not dividing N*p:
   - l1: a_l1 != 0 mod p and kronecker(a_l1^2 - 4*l1, p) == 1  (excludes N(C_ns))
   - l2: a_l2 != 0 mod p and kronecker(a_l2^2 - 4*l2, p) == -1 (excludes N(C_split))
   - l3: u = a_l3^2 / l3 mod p not in {0,1,2,4} and u^2 - 3u + 1 != 0 mod p (excludes A4, S4, A5)
*/
find_galois_witnesses(E, N, p) = {
  my(l1=0, al1=0, l2=0, al2=0, l3=0, al3=0, a, d, k, u, q);
  forprime(q = 2, 2000,
    if(N % q == 0 || q == p, next);
    a = ellap(E, q);
    if(a % p != 0,
      d = (a^2 - 4*q) % p;
      k = kronecker(d, p);
      if(l1 == 0 && k == 1, l1 = q; al1 = a);
      if(l2 == 0 && k == -1, l2 = q; al2 = a);
      if(l3 == 0,
        u = lift(Mod(a, p)^2 / Mod(q, p));
        if(u != 0 && u != 1 && u != 2 && u != 4 && ((u^2 - 3*u + 1) % p != 0),
          l3 = q; al3 = a
        )
      )
    );
    if(l1 && l2 && l3, break)
  );
  [l1, al1, l2, al2, l3, al3];
}

/* Gate 2: p-Saturation prover via injective reduction mod q_1, ..., q_r
   Finds r good primes q_i not dividing N*p with cyclic p-Sylow subgroup (p | d1, p \nmid d2)
   such that det(log_{g_i}(P_j mod q_i) mod p) != 0 mod p.
*/
prove_p_saturation(E, N, p, gens) = {
  my(r = #gens, qlist = List(), M = matrix(0, r), q, Eq, grp, d1, d2, gvec, g1, row, j, Pbar, lg, Mnew);
  forprime(q = 5, 10000,
    if(N % q == 0 || q == p, next);
    Eq = ellinit(E[1..5], Mod(1, q));
    grp = ellgroup(Eq);
    d1 = grp[1];
    d2 = if(#grp >= 2, grp[2], 1);
    if(d1 % p != 0 || d2 % p == 0, next);
    gvec = ellgenerators(Eq);
    g1 = gvec[1];
    row = vector(r);
    for(j = 1, r,
      Pbar = [Mod(numerator(gens[j][1]), q)/Mod(denominator(gens[j][1]), q),
              Mod(numerator(gens[j][2]), q)/Mod(denominator(gens[j][2]), q)];
      if(d2 > 1, break);
      lg = elllog(Eq, Pbar, g1, d1);
      row[j] = Mod(lg, p);
    );
    if(d2 > 1, next);
    Mnew = matconcat([M; row]);
    if(matrank(Mnew) > matrank(M),
      M = Mnew;
      listput(qlist, q);
      if(#qlist == r, break)
    )
  );
  if(#qlist == r,
    [1, Vec(qlist), lift(matdet(M))],
    [0, [], 0]
  );
}

vec_join_comma(v) = {
  my(s = "");
  for(i = 1, #v,
    if(i > 1, s = Str(s, ","));
    s = Str(s, v[i]);
  );
  s;
}

certify_curve_primes(label, plist) = {
  my(E = ellinit(label), N = ellglobalred(E)[1], tam = ellglobalred(E)[3],
     tors = elltors(E)[1], isom = #ellisomat(E)[1],
     gens = E.gen, r = #gens, cinf = if(E.disc > 0, 2, 1),
     i, p, ap, anom, gw, sat, reg0, vreg, prec, L, reg, vL, rts, alpha, eul, norm_fac, ratio, rat_mod);
  for(i = 1, #plist,
    p = plist[i];
    if(p < 5 || N % p == 0, next);
    ap = ellap(E, p);
    if(ap % p == 0, next);
    anom = (p + 1 - ap) % p;
    if(anom == 0, next);
    gw = find_galois_witnesses(E, N, p);
    sat = prove_p_saturation(E, N, p, gens);
    reg0 = ellpadicregulator(E, p, 4, gens);
    vreg = valuation(reg0, p);
    prec = vreg + 4;
    L = ellpadicL(E, p, prec, 0, r, 1);
    reg = ellpadicregulator(E, p, prec, gens);
    vL = valuation(L, p);
    rts = polrootspadic(x^2 - ap*x + p, p, prec + 4);
    alpha = if(valuation(rts[1], p) == 0, rts[1], rts[2]);
    eul = (1 - 1/alpha)^2;
    norm_fac = r! * cinf * eul * reg * tam / (tors^2);
    ratio = L / norm_fac;
    rat_mod = lift(Mod(truncate(ratio), p));
    printf("CERT|%s|%d|%d|%d|%d|%d|%d|%d|%d,%d,%d,%d,%d,%d|%d|%s|%d|%d|%d|%d|%d\n",
      label, N, r, p, ap, tam, tors, isom,
      gw[1], gw[2], gw[3], gw[4], gw[5], gw[6],
      sat[1], vec_join_comma(sat[2]), sat[3],
      prec, vL, vreg, rat_mod);
  );
}

certify_curve_primes("389a1", [5, 7, 11, 13, 17, 19]);
certify_curve_primes("433a1", [7, 11, 13, 17, 19]);
certify_curve_primes("446d1", [7, 11, 13]);
certify_curve_primes("563a1", [7, 11, 13, 17]);
certify_curve_primes("571b1", [5, 7, 11, 13, 17]);
certify_curve_primes("643a1", [5, 7, 11, 13, 17]);
quit;
