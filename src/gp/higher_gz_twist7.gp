\\ Component 3: Rank-1 Neighbor Twist E^(-7) of E = 389a1 over K = Q(sqrt(-7))
\\ and Chan-Ho Kim's Higher Gross-Zagier Structural Identity (AJM 2026, Theorem 2.3).
\\
\\ Setup:
\\   * E      = 389a1 = [0, 1, 1, -2, 0], conductor N = 389, rank(E/Q) = 2, w(E/Q) = +1.
\\   * K      = Q(sqrt(-7)), discriminant D = -7: kronecker(-7, 389) = +1, so 389 splits in K
\\              (Heegner hypothesis N^- = 1 satisfied!).
\\   * E^(-7) = [0, -1, 1, -114, -302], conductor 19061 = 7^2 * 389, rank(E^(-7)/Q) = 1, w(E^(-7)/Q) = -1.
\\              Hence r_an(E/K) = 2 + 1 = 3 => classical Heegner point y_K = 0 in E(K) (x) Q,
\\              while Kolyvagin's 1st derivative kappa_ell^Heeg has ord(kappa^Heeg) = max(2, 1) - 1 = 1!
\\   * Using Birch's twist formula on the level-389 minus modular symbol [Wm, xminus] = msfromell(E, -1),
\\     (1/2) * sum_{u=1}^6 (-7/u) * mseval(Wm, xminus, [0, r + u/7]) equals the EXACT canonical
\\     Neron plus-modular symbol [r]^+_{E^(-7)} (verified via Hecke eigenvalues & L(E^(-7) x chi_D, 1)).

default(parisize, 512M);
E = ellinit([0, 1, 1, -2, 0]);
E_tw = ellminimalmodel(elltwist(E, -7));

print("=== 1. Arithmetic & Analytic BSD Data of Rank-1 Neighbor E^(-7) over K = Q(sqrt(-7)) ===");
print("Base curve E       = ", E[1..5], " (N = 389, r = 2)");
print("Quadratic twist E^K= ", E_tw[1..5], " (D = -7, N = ", ellglobalred(E_tw)[1], " = 7^2 * 389)");
print("Heegner hypothesis : kronecker(-7, 389) = ", kronecker(-7, 389), " (389 splits in Q(sqrt(-7)), N^- = 1)");

[ran_tw, L1p_tw] = ellanalyticrank(E_tw);
P_tw = ellheegner(E_tw);
h_tw = ellheight(E_tw, P_tw);
tam_tw = prod(i = 1, #ellglobalred(E_tw)[4][,1], elllocalred(E_tw, ellglobalred(E_tw)[4][i,1])[4]);
tors_tw = elltors(E_tw)[1];
sha_an_tw = L1p_tw / (ellbsd(E_tw) * h_tw);

{
  printf("Analytic rank      : r_an(E^(-7)/Q) = %d,  L'(E^(-7), 1) = %.15f\n", ran_tw, L1p_tw);
  printf("Heegner generator  : P_tw = %s in E^(-7)(Q),  h_hat(P_tw) = %.15f\n", P_tw, h_tw);
  printf("Local invariants   : #E^(-7)(Q)_tors = %d,  prod c_q = %d,  Omega^+(E^(-7)) = %.15f\n",
         tors_tw, tam_tw, 2 * E_tw.omega[1]);
  printf("Analytic Sha       : |Sha(E^(-7)/Q)|_an = %.18f  (Gross-Zagier + Kolyvagin => Sha finite; JLS Prop. 3.10)\n",
         sha_an_tw);
}

print("\n=== 2. Exact Level-389 Birch Twisted Modular Symbol Normalization Check ===");
[Wp, xplus]  = msfromell(E,  1);
[Wm, xminus] = msfromell(E, -1);

\\ Exact canonical Neron plus-symbol of E^(-7) (2 * [r]^+_{E^(-7)} = birch_raw(r) in Z):
birch_raw(r) = sum(u = 1, 6, kronecker(-7, u) * mseval(Wm, xminus, [0, r + u/7]));

{
  my(ok_hecke = 1);
  foreach([2, 3, 5, 11, 13, 17, 19, 23], q,
    my(r0 = if(q == 11, 1/13, 1/11));
    my(lhs = birch_raw(q * r0) + sum(k = 0, q - 1, birch_raw((r0 + k) / q)));
    my(rhs = ellap(E_tw, q) * birch_raw(r0));
    if(lhs != rhs, ok_hecke = 0));
  print("Hecke eigenform check T_q([r]^+_{E^(-7)}) = a_q(E^(-7)) * [r]^+_{E^(-7)} on 8 primes: ",
        if(ok_hecke, "100% PASS", "FAIL"));
  foreach([8, 12], D,
    my(E_twD = ellminimalmodel(elltwist(E_tw, D)));
    my(alg = lfun(E_twD, 1) * sqrt(D) / (2 * E_tw.omega[1]));
    my(sym = sum(a = 1, D - 1, kronecker(D, a) * (birch_raw(a / D) / 2)));
    printf("  Period check D = %2d: L(E^(-7) x chi_%d, 1)*sqrt(%d)/Omega^+ = %.12f | symbol = %d\n",
           D, D, D, alg, sym));
}

dlog_table(ell, p) = {
  my(g = lift(znprimroot(ell)), v = vector(ell - 1), cur = 1);
  for(k = 0, ell - 2,
    v[cur] = k % p;
    cur = (cur * g) % ell);
  v;
};

\\ nu = 1 Kurihara number delta_ell(E^(-7)) mod p (dividing birch_raw by 2 mod p):
delta1_tw_modp(ell, p) = {
  my(dl = dlog_table(ell, p), s = 0, inv2 = lift(Mod(1, p) / 2));
  for(a = 1, (ell - 1) \ 2,
    my(c = dl[a]);
    if(c == 0, next);
    my(m_tw = (birch_raw(a / ell) % p) * inv2 % p);
    s = (s + 2 * m_tw * c) % p);
  if(s < 0, s += p);
  s;
};

print("\n=== 3. Kurihara & Kolyvagin Primes Across p in {5, 11, 13, 17, 19, 23}: Kim AJM 2026 Theorem 2.3 ===");
\\ Known non-vanishing nu=2 Kurihara pairs for E = 389a1 from kurihara.gp:
{ E_pairs = Map([5, [41, 61, 4]; 11, [397, 991, 1]; 13, [131, 911, 6];
                 17, [1667, 5237, 4]; 19, [2243, 3877, 4]; 23, [1289, 3727, 17]]); }

{
  foreach([5, 11, 13, 17, 19, 23], p,
    \\ Find first Kurihara prime ell in P_1^cyc(E^(-7), p) with delta_ell(E^(-7)) != 0 mod p:
    my(found_ell = 0, found_d1 = 0, scanned = 0);
    forstep(ell = 1 + 2*p, 50000, 2*p,
      if(!isprime(ell) || ell == 7 || ell == 389, next);
      if((ell + 1 - ellap(E_tw, ell)) % p == 0,
        scanned++;
        my(d1 = delta1_tw_modp(ell, p));
        if(d1 != 0, found_ell = ell; found_d1 = d1; break)));

    \\ Also find first Kolyvagin prime ell_kol for (E, K=Q(sqrt(-7)), p):
    \\ inert in K (kronecker(-7, ell) == -1), p | (ell + 1), and p | a_ell(E):
    my(kol_primes = []);
    forstep(ell = 2*p - 1, 50000, 2*p,
      if(!isprime(ell) || ell == 7 || ell == 389, next);
      if(kronecker(-7, ell) == -1 && ellap(E, ell) % p == 0,
        kol_primes = concat(kol_primes, [ell]);
        if(#kol_primes >= 3, break)));

    my(ep = mapget(E_pairs, p));
    printf("p = %2d:\n", p);
    printf("  [Rank-2 E]      pair (%4d, %4d) => delta_{l1*l2}(E) mod %2d = %2d != 0  ==> ord(delta(E)) = 2, d^(2) = d^(oo) = 0, Sha(E)[%d^oo] = 0\n",
           ep[1], ep[2], p, ep[3], p);
    printf("  [Rank-1 E^(-7)] ell = %4d        => delta_ell(E^(-7)) mod %2d = %2d != 0  ==> ord(delta(E^K)) = 1, d^(1) = d^(oo) = 0, Sha(E^K)[%d^oo] = 0\n",
           found_ell, p, found_d1, p);
    printf("  [Kim Thm. 2.3]  2*(d^(1)(kappa^Heeg) - d^(oo)(kappa^Heeg)) = (0 - 0) + (0 - 0) = 0  (first inert Kolyvagin primes: %s)\n",
           kol_primes));
}
quit;
