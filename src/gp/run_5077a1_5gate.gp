default(parisizemax, 4800M);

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

prove_p_saturation(E, N, p, gens) = {
  my(r = #gens, qlist = List(), M = matrix(0, r), q, Eq, grp, d1, d2, gvec, g1, row, j, Pbar, lg, Mnew);
  forprime(q = 5, 10000,
    if(N % q == 0 || q == p, next);
    Eq = ellinit(E[1..5], Mod(1, q));
    grp = ellgroup(Eq);
    d1 = grp[1];
    d2 = if(#grp >= 2, grp[2], 1);
    if(d1 % p != 0 || d2 > 1, next);
    gvec = ellgenerators(Eq);
    g1 = gvec[1];
    row = vector(r);
    for(j = 1, r,
      Pbar = [Mod(numerator(gens[j][1]), q)/Mod(denominator(gens[j][1]), q),
              Mod(numerator(gens[j][2]), q)/Mod(denominator(gens[j][2]), q)];
      lg = elllog(Eq, Pbar, g1, d1);
      row[j] = Mod(lg, p);
    );
    Mnew = matconcat([M; row]);
    if(matrank(Mnew) > matrank(M),
      M = Mnew;
      listput(qlist, q);
      if(#qlist == r, break)
    )
  );
  if(#qlist == r, [1, Vec(qlist), lift(matdet(M))], [0, [], 0]);
}

vec_join_comma(v) = {
  my(s = "");
  for(i = 1, #v, if(i > 1, s = Str(s, ",")); s = Str(s, v[i]));
  s;
}

run_5077a1() = {
  my(E = ellinit("5077a1"), N = ellglobalred(E)[1], tam = ellglobalred(E)[3],
     tors = elltors(E)[1], isom = #ellisomat(E)[1],
     gens = E.gen, r = #gens, cinf = if(E.disc > 0, 2, 1),
     p = 7, ap = ellap(E, 7), gw, sat, prec = 5, L, reg, vL, vreg, rts, alpha, eul, ratio, rat_mod);
  gw = find_galois_witnesses(E, N, p);
  sat = prove_p_saturation(E, N, p, gens);
  L = ellpadicL(E, p, prec, 0, r, 1);
  reg = ellpadicregulator(E, p, prec, gens);
  vL = valuation(L, p);
  vreg = valuation(reg, p);
  rts = polrootspadic(x^2 - ap*x + p, p, prec + 4);
  alpha = if(valuation(rts[1], p) == 0, rts[1], rts[2]);
  eul = (1 - 1/alpha)^2;
  ratio = L / (r! * cinf * eul * reg * tam / (tors^2));
  rat_mod = lift(Mod(truncate(ratio), p));
  printf("CERT|5077a1|%d|%d|%d|%d|%d|%d|%d|%d,%d,%d,%d,%d,%d|%d|%s|%d|%d|%d|%d|%d\n",
    N, r, p, ap, tam, tors, isom,
    gw[1], gw[2], gw[3], gw[4], gw[5], gw[6],
    sat[1], vec_join_comma(sat[2]), sat[3],
    prec, vL, vreg, rat_mod);
}

run_5077a1();
quit;
