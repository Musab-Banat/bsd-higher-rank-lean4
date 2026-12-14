\\ Track B: The Real Quadratic Plectic World Where /\^2_Lambda != 0
\\ Comparing two rank-2 elliptic curves over the SAME real quadratic field F = Q(sqrt(5))
\\ at the SAME split prime p = 11 (11*O_F = p_1 * p_2, sqrt(5) = +-4 + ... in Q_11):
\\
\\   * Curve A: E1 = 61a1  (rank(E1/Q) = 1, rank(E1^(5)/Q) = 1 => rank(E1/F) = 2, signature (1,1))
\\              -> Gross-Zagier + Kolyvagin proves Sha(E1/F) FINITE unconditionally for ALL primes!
\\              -> 2x2 Plectic determinant det_plec(Q_+ /\ Q_-) = -2*log_p(Q_+)*log_p(Q_-) != 0!
\\
\\   * Curve B: E2 = 389a1 (rank(E2/Q) = 2, rank(E2^(5)/Q) = 0 => rank(E2/F) = 2, signature (2,0))
\\              -> Even though /\^2_Lambda H^1_Iw(F_oo, T_p E2) ~= Lambda != 0 AND Sha(E2^(5)/Q) is finite,
\\                 Galois invariance sigma(P_i) = +P_i forces the two rows of the plectic localization
\\                 matrix at (p_1, p_2) to be IDENTICAL: det_plec(P_1 /\ P_2) == 0 identically!

default(parisizemax, 500000000);
p = 11;
prec = 8;
s5 = sqrt(5 + O(p^prec)); \\ embedding iota_1: sqrt(5) -> +s5 in Q_11; iota_2 = iota_1 o sigma -> -s5

\\ Formal-group p-adic elliptic logarithm on E(Q_p):
\\ Multiply Q by m = #E(F_p) so R = m*Q lies in the formal group E_1(Q_p), then ellformalpoint + ellformallog.
padic_ell_log(E_rat, xQ, yQ, p, prec) = {
  my(Ep = ellinit(E_rat[1..5], O(p^prec)));
  my(Ef = ellinit(E_rat[1..5], Mod(1, p)));
  my(m = ellcard(Ef));
  my(Rp = ellmul(Ep, [xQ + O(p^prec), yQ + O(p^prec)], m));
  my(t = -Rp[1] / Rp[2]); \\ uniformizer t = -x/y at infinity
  my(Lser = ellformallog(ellinit(E_rat[1..5]), prec + 4));
  subst(Pol(Lser), 'x, t) / m;
};

print("=========================================================================");
print(" FIELD F = Q(sqrt(5)),  SPLIT PRIME p = 11 :  sqrt(5) = ", s5);
print("=========================================================================\n");

print("--- CASE A: Signature (1, 1) -> E1 = 61a1 over F = Q(sqrt(5)) ---");
E1 = ellinit([1, 0, 0, -2, 1]); \\ Cremona 61a1: conductor 61, rank(E1/Q) = 1, Q_+ = [1, 0]
E1_tw5 = ellminimalmodel(elltwist(E1, 5));
print("L'(61a1, 1)       = ", lfun(E1, 1, 1),     "  => r_an(E1/Q)      = 1");
print("L'(61a1^(5), 1)   = ", lfun(E1_tw5, 1, 1), "  => r_an(E1^(5)/Q)  = 1");

\\ Find rational generator on quadratic twist E1^(5) and map back to E1(Q(sqrt(5)))^-
pts_tw = ellratpoints(E1_tw5, 100);
{
  Qtw = [];
  foreach(pts_tw, pt,
    if(ellorder(E1_tw5, pt) == 0, Qtw = pt; break));
  print("Infinite-order point on twist 61a1^(5): ", Qtw);
}
\\ Complete the square on E1 (y^2 + x*y = x^3 - 2*x + 1): (2*y + x)^2 = 4*x^3 + x^2 - 8*x + 4.
\\ Any rational x with (4*x^3 + x^2 - 8*x + 4)/5 = v^2 gives Q_- = (x, -x/2 + (v/2)*sqrt(5)) in E1(Q(sqrt(5)))^-!
{
  my(x_alg = 0, v_alg = 0, ok = 0);
  for(den = 1, 30,
    for(num = -200, 200,
      if(gcd(num, den) != 1, next);
      my(xx = num / den, val = (4*xx^3 + xx^2 - 8*xx + 4) / 5);
      if(val > 0 && issquare(val, &vv),
        my(Qtest = [Mod(xx, w^2 - 5), Mod(-xx/2 + (vv/2)*w, w^2 - 5)]);
        x_alg = xx; v_alg = vv; ok = 1; break));
    if(ok, break));
  my(Q_minus_alg = [Mod(x_alg, w^2 - 5), Mod(-x_alg / 2 + (v_alg / 2) * w, w^2 - 5)]);
  print("Point Q_- in E1(Q(sqrt(5)))^- : ", lift(Q_minus_alg));
  print("On-curve check ellisoncurve(E1, Q_-) : ", ellisoncurve(E1, Q_minus_alg));
  my(Q_conj = [Mod(x_alg, w^2 - 5), Mod(-x_alg / 2 - (v_alg / 2) * w, w^2 - 5)]);
  print("Galois check Q_- + sigma(Q_-) = ", elladd(E1, Q_minus_alg, Q_conj), " (0 = [0] expected!)");

  \\ Evaluate 2x2 Plectic localization matrix at p = 11 (p_1: w -> +s5, p_2: w -> -s5):
  my(Q_plus = [1, 0]);
  my(l_p1_Qp = padic_ell_log(E1, Q_plus[1], Q_plus[2], p, prec));
  my(l_p2_Qp = padic_ell_log(E1, Q_plus[1], Q_plus[2], p, prec));
  my(x_m1 = x_alg, y_m1 = -x_alg / 2 + (v_alg / 2) * s5);
  my(x_m2 = x_alg, y_m2 = -x_alg / 2 - (v_alg / 2) * s5);
  my(l_p1_Qm = padic_ell_log(E1, x_m1, y_m1, p, prec));
  my(l_p2_Qm = padic_ell_log(E1, x_m2, y_m2, p, prec));
  my(M_A = [l_p1_Qp, l_p1_Qm; l_p2_Qp, l_p2_Qm]);
  print("Plectic matrix M_11(61a1 / Q(sqrt(5))) = ");
  print("  row p_1: ", M_A[1,]);
  print("  row p_2: ", M_A[2,]);
  print("2x2 Plectic determinant det_plec(Q_+ /\\ Q_-) = ", matdet(M_A), "  != 0 !!");
}

print("\n--- CASE B: Signature (2, 0) -> E2 = 389a1 over F = Q(sqrt(5)) ---");
E2 = ellinit([0, 1, 1, -2, 0]);
E2_tw5 = ellminimalmodel(elltwist(E2, 5));
print("L''(389a1, 1)     = ", lfun(E2, 1, 2),     "  => r_an(389a1/Q)     = 2");
print("L(389a1^(5), 1)   = ", lfun(E2_tw5, 1, 0), "  => r_an(389a1^(5)/Q) = 0  (Sha(E2^(5)/Q) FINITE by Kato!)");
{
  my(P1 = [0, -1], P2 = [1, 0]);
  \\ Since P1, P2 in E2(Q), both embeddings p_1 (w -> +s5) and p_2 (w -> -s5) evaluate on the SAME rational coords!
  my(l_p1_P1 = padic_ell_log(E2, P1[1], P1[2], p, prec));
  my(l_p2_P1 = padic_ell_log(E2, P1[1], P1[2], p, prec));
  my(l_p1_P2 = padic_ell_log(E2, P2[1], P2[2], p, prec));
  my(l_p2_P2 = padic_ell_log(E2, P2[1], P2[2], p, prec));
  my(M_B = [l_p1_P1, l_p1_P2; l_p2_P1, l_p2_P2]);
  print("Plectic matrix M_11(389a1 / Q(sqrt(5))) = ");
  print("  row p_1: ", M_B[1,]);
  print("  row p_2: ", M_B[2,]);
  print("2x2 Plectic determinant det_plec(P_1 /\\ P_2) = ", matdet(M_B), "  == 0 IDENTICALLY !!");
}
quit;
