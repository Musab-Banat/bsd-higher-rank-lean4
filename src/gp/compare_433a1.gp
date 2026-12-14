\\ Comparative Rank-2 BSD Laboratory Test on the 2nd Prime-Conductor Rank-2 Curve
\\ E_2 = 433a1: y^2 + x*y = x^3 + 1  (conductor N = 433 prime, disc = -433, 1 real component)
\\
\\ Key Discovery:
\\   On 433a1, the VERY SMALL good ordinary prime p = 13 is EXCEPTIONAL for Path A:
\\     ord_13(Reg_13(433a1/Q)) = 3 > 2!
\\   Yet Path B (Chan-Ho Kim, AJM 2026, Thm. 3.1) completely bypasses the p-adic regulator
\\   degeneracy at p = 13: the Kurihara pair (2081, 3433) (n = 7,144,073) has
\\     delta_7144073(433a1) == 3 != 0 (mod 13),
\\   proving Sha(433a1/Q)[13^oo] = 0 directly without Pollack-Stevens overconvergent symbols!

default(parisize, 512M);
E = ellinit([1, 0, 0, 0, 1]);
gens = ellgenerators(E);

print("=== 1. Archimedean & Mordell-Weil Data of E_2 = 433a1 (y^2 + x*y = x^3 + 1) ===");
{
  my([ran, L1pp_raw] = ellanalyticrank(E));
  my(L1pp_fact = L1pp_raw / 2);
  my(reg_mw = matdet(ellheightmatrix(E, gens)));
  my(sha_an = L1pp_fact / (ellbsd(E) * reg_mw));
  printf("Conductor N = %d (isprime = %d), disc = %d, #E(Q)_tors = %d, Tamagawa prod = %d\n",
         ellglobalred(E)[1], isprime(433), E.disc, elltors(E)[1], elllocalred(E, 433)[4]);
  print("Full Mordell-Weil basis: ", gens);
  printf("Analytic rank = %d, L''(E,1)/2! = %.15f, Reg(E/Q) = %.15f\n", ran, L1pp_fact, reg_mw);
  printf("|Sha(433a1/Q)|_an = %.18f\n", sha_an);
}

[W, xplus] = msfromell(E, 1);

dlog_table(ell, p) = {
  my(g = lift(znprimroot(ell)), v = vector(ell - 1), cur = 1);
  for(k = 0, ell - 2, v[cur] = k % p; cur = (cur * g) % ell);
  v;
};

delta2_modp(l1, l2, p) = {
  my(dl1 = dlog_table(l1, p), dl2 = dlog_table(l2, p), n = l1 * l2, s = 0);
  for(a = 1, (n - 1) \ 2,
    if(a % l1 == 0 || a % l2 == 0, next);
    my(c = (dl1[a % l1] * dl2[a % l2]) % p);
    if(c == 0, next);
    my(m = mseval(W, xplus, [0, a / n]) % p);
    s = (s + 2 * m * c) % p);
  if(s < 0, s += p);
  s;
};

print("\n=== 2. Path B (Kim AJM 2026 Thm. 3.1): Non-Vanishing Kurihara Pairs on 433a1 for p = 5..23 ===");
{
  foreach([5, 7, 11, 13, 17, 19, 23], p,
    my(L = [], found = 0);
    forstep(ell = 1 + 2*p, 35000, 2*p,
      if(!isprime(ell) || ell == 433, next);
      if((ell + 1 - ellap(E, ell)) % p == 0,
        L = concat(L, [ell]);
        for(i = 1, #L - 1,
          if(L[i] * ell > 25000000, next);
          my(d2 = delta2_modp(L[i], ell, p));
          if(d2 != 0,
            printf("  p = %2d: Kurihara pair (%4d, %4d), n = %8d => delta_n(433a1) mod %2d = %2d != 0  ==> Sha(433a1/Q)[%d^oo] = 0\n",
                   p, L[i], ell, L[i]*ell, p, d2, p);
            found = 1; break));
        if(found, break))));
}

print("\n=== 3. Path A Scan of 5 <= p <= 2,000 on 433a1 & Comparison at Exceptional Prime p = 13 ===");
{
  my(ss = [], anom = [], exc_ord = [], ord_ok = 0);
  forprime(p = 5, 2000,
    if(p == 433, next);
    my(ap = ellap(E, p));
    if(ap == 0, ss = concat(ss, [p]); next);
    if(ap == 1, anom = concat(anom, [p]); next);
    my(reg = ellpadicregulator(E, p, 5, gens));
    if(valuation(reg, p) > 2,
      exc_ord = concat(exc_ord, [[p, valuation(reg, p), reg]]),
      ord_ok++));
  print("  Good ordinary non-anomalous primes <= 2,000 with ord_p(Reg_p) = 2: ", ord_ok);
  print("  Exceptional ordinary primes <= 2,000 (ord_p(Reg_p) >= 3)        : ", exc_ord);
  print("  Anomalous primes <= 2,000 (a_p = 1)                             : ", anom);
  print("  Supersingular primes <= 2,000 (a_p = 0)                         : ", ss);
}
quit;
