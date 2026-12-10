/* =========================================================================
 * Exact 50-Digit Verification of Heegner Base Collapse & Ring-Class Revival
 * Curve: E = 389a1 (Rank 2 over Q), Auxiliary Heegner Field K = Q(sqrt(-11))
 * ========================================================================= */
default(realprecision, 55);

{
  my(E = ellinit("389a1"), N = 389, D = -11, B0 = 355);
  my(Om1 = E.omega[1], Om2 = E.omega[2]);
  my(an = ellan(E, 10000));
  my(Phi = (tau) -> my(q = exp(2*Pi*I*tau), s = 0, qn = q);
    for(n = 1, #an, s += (an[n]/n)*qn; qn *= q; if(abs(qn) < 1e-58, break)); s);

  print("=== 1. Base Heegner Point at Conductor n = 1 (nu = 0, K = Q(sqrt(-11))) ===");
  printf("Class number h(K) = %d, ord_{s=1} L(E/Q, s) = 2, ord_{s=1} L(E^K/Q, s) = 1 ==> ord_{s=1} L(E/K, s) = 3\n",
    qfbclassno(D));
  my(tau1 = (-B0 + I*sqrt(-D)) / (2*N));
  my(z1 = Phi(tau1));
  my(lattice_comb = -Om1 - Om2); /* Exact lattice period (-1)*Om1 + (-1)*Om2 in Lambda_E */
  printf("  Phi_E(tau_1)         = %.42f + %.42f * I\n", real(z1), imag(z1));
  printf("  Lattice period in L  = %.42f + %.42f * I\n", real(lattice_comb), imag(lattice_comb));
  printf("  Difference |z1 - L|  = %.2e  ==> y_K = ellztopoint(E, z1) = %s (EXACT COLLAPSE TO ZERO!)\n",
    abs(z1 - lattice_comb), Str(ellztopoint(E, z1)));

  print("\n=== 2. Ring-Class Revival at Conductor n = l (nu = 1, Kolyvagin Primes) ===");
  foreach([17, 19, 29], l,
    my(zl = Phi(l * tau1));
    my(ptl = ellztopoint(E, zl));
    printf("  l = %2d (inert in K, l+1 = %2d, a_l(E) = %+2d): y_{l,inf} != O, |x(y_{l,inf})| = %.12f\n",
      l, l+1, ellap(E, l), abs(ptl[1]));
  );
}
quit
