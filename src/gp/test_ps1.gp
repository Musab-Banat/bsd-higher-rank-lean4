\\ Verify 1-Pass Greenberg-Pollack-Stevens formula for L_p(E, T) mod (p^2, T^3)
\\ against PARI's built-in ellpadicL on 389a1 at p = 5, 7, 11.

default(parisizemax, 500000000);
E = ellinit([0,1,1,-2,0]);
[W, xplus] = msfromell(E, 1);
N = 389;

sym_plus(r) = if(r == oo, 0, -mseval(W, xplus, [r, oo]) / 2);

phi_a(r, p, a_p2) = if(r == oo, Mod(0, p^2), Mod(sym_plus(r), p^2) - Mod(sym_plus(p*r), p^2) / Mod(a_p2, p^2));
phi_div(s, r, p, a_p2) = phi_a(s, p, a_p2) - phi_a(r, p, a_p2);

coset_id(c, d, p) = {
  my(cN = c % N, dN = d % N, cp = c % p, dp = d % p);
  if(cN < 0, cN += N); if(dN < 0, dN += N);
  if(cp < 0, cp += p); if(dp < 0, dp += p);
  my(iN = if(cN == 0, N, (dN * lift(Mod(cN, N)^(-1))) % N));
  my(ip = if(cp == 0, p, (dp * lift(Mod(cp, p)^(-1))) % p));
  iN * (p + 1) + ip + 1;
};

eval_m1_mod_p(b, Q, p, repA, repB, repC, repD, m0_tab, m1_tab) = {
  my(g = gcd(b, Q)); b \= g; Q \= g;
  my(x = b, y = Q, pm2 = 0, pm1 = 1, qm2 = 1, qm1 = 0, sgn = -1, tot = 0);
  while(y != 0,
    my(a = x \ y, rem = x - a * y);
    my(pk = a * pm1 + pm2, qk = a * qm1 + qm2);
    my(mA = pk, mB = sgn * pm1, mC = qk, mD = sgn * qm1);
    my(idx = coset_id(mC, mD, p));
    my(gA = (mA * repD[idx] - mB * repC[idx]) % p);
    my(gB = (-mA * repB[idx] + mB * repA[idx]) % p);
    my(val = (-gA * gB * m0_tab[idx] + gA * gA * m1_tab[idx]) % p);
    tot = (tot - val) % p;
    x = y; y = rem; pm2 = pm1; pm1 = pk; qm2 = qm1; qm1 = qk; sgn = -sgn;
  );
  if(tot < 0, tot += p);
  tot;
};

test_p(p) = {
  my(ap = ellap(E, p), M = N * p);
  my(rt = polrootspadic(x^2 - ap*x + p, p, 6));
  my(alpha = if(valuation(rt[1], p) == 0, rt[1], rt[2]));
  my(a_p2 = lift(Mod(alpha, p^2)), a_p = a_p2 % p);
  my(ainv_p = lift(Mod(a_p, p)^(-1)), ainv_p2 = lift(Mod(a_p2, p^2)^(-1)));

  my(nC = (N + 1) * (p + 1));
  my(repA = vector(nC), repB = vector(nC), repC = vector(nC), repD = vector(nC));
  my(m0_tab = vector(nC), m1_tab = vector(nC));

  for(iN = 0, N,
    for(ip = 0, p,
      my(idx = iN * (p + 1) + ip + 1);
      my(cN = if(iN == N, 0, 1), dN = if(iN == N, 1, iN));
      my(cp = if(ip == p, 0, 1), dp = if(ip == p, 1, ip));
      my(C = lift(chinese(Mod(cN, N), Mod(cp, p))));
      my(D = lift(chinese(Mod(dN, N), Mod(dp, p))));
      if(C == 0, C = M);
      while(gcd(C, D) != 1, C += M);
      my([u, v, g] = bezout(D, -C));
      repA[idx] = u; repB[idx] = v; repC[idx] = C; repD[idx] = D;
      my(s = if(D == 0, oo, v / D), r = u / C);
      m0_tab[idx] = lift(phi_div(s, r, p, a_p2)) % p;
      my(acc1 = 0);
      for(a = 0, p - 1,
        my(sa = if(s == oo, oo, (s + a) / p), ra = (r + a) / p);
        acc1 = (acc1 + a * lift(phi_div(sa, ra, p, a_p2))) % p);
      m1_tab[idx] = (ainv_p * acc1) % p;
    ));

  my(dir1 = 0);
  for(a = 0, p - 1, dir1 = (dir1 + a * lift(phi_div((3/8 + a)/p, oo, p, a_p2))) % p);
  dir1 = (ainv_p * dir1) % p;
  printf("p=%2d: m1({3/8}-{oo}) via coset CF = %d vs direct = %d\n",
         p, eval_m1_mod_p(3, 8, p, repA, repB, repC, repD, m0_tab, m1_tab), dir1);

  my(c0_L = Mod(0, p^2), c1_L = Mod(0, p^2), c2_L = Mod(0, p^2));
  my(log_gam = log(1 + p + O(p^5)));
  for(c = 1, p - 1,
    my(m0_c = phi_div(c / p, oo, p, a_p2));
    my(s1 = 0, s2 = 0, s3 = 0);
    for(b = 0, p - 1,
      my(m0_cb = lift(phi_div((c + b*p) / p^2, oo, p, a_p2)));
      my(m1_cb = eval_m1_mod_p(c + b*p, p^2, p, repA, repB, repC, repD, m0_tab, m1_tab));
      s1 = (s1 + b * m0_cb + p * m1_cb) % (p^2);
      s2 = (s2 + b^2 * m0_cb + 2 * b * p * m1_cb) % (p^2);
      s3 = (s3 + b^3 * (m0_cb % p)) % p;
    );
    my(m1_c = Mod(ainv_p2 * s1, p^2));
    my(m2_c = Mod(ainv_p2 * s2, p^2));
    my(m3_c = Mod(ainv_p * s3, p));

    my(wc = teichmuller(c + O(p^5)));
    my(u0 = (c - wc) / wc, u1 = p / wc);
    my(U = u0 + u1 * 'z + O('z^4));
    my(ell_poly = (U - U^2/2 + U^3/3 - U^4/4) / log_gam);
    my(bin2_poly = ell_poly * (ell_poly - 1) / 2);

    c0_L += m0_c / Mod(a_p2, p^2);
    c1_L += (Mod(polcoeff(ell_poly, 0), p^2) * m0_c
           + Mod(polcoeff(ell_poly, 1), p^2) * m1_c
           + Mod(polcoeff(ell_poly, 2), p^2) * m2_c) / Mod(a_p2, p^2);
    c2_L += (Mod(polcoeff(bin2_poly, 0), p^2) * m0_c
           + Mod(polcoeff(bin2_poly, 1), p^2) * m1_c
           + Mod(polcoeff(bin2_poly, 2), p^2) * m2_c
           + Mod(p * lift(Mod(polcoeff(bin2_poly, 3) / p, p)) * lift(m3_c), p^2)) / Mod(a_p2, p^2);
  );
  my(ref = ellpadicL(E, p, 3));
  printf("p=%2d: OUR [c0, c1, c2] mod p^2 = [%d, %d, %d] | PARI ellpadicL = %s\n",
         p, lift(c0_L), lift(c1_L), lift(c2_L), ref);
};

test_p(5);
test_p(7);
quit;
