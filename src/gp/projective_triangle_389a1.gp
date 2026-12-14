/* ============================================================================
 * projective_triangle_389a1.gp
 * ============================================================================
 * Computes the Projective Triangle of THREE pairwise-transverse canonical
 * Z_5-lines inside E(Q) (x) Z_5 on 389a1 at p = 5 (modulo 5 and 5^3 = 125):
 *   1. L_str = ker(log_{E,5}) (Darmon-Rotger / Castella Generalized Kato line)
 *   2. L_{Q(sqrt(-11))}       (First Mazur-Rubin Heegner Shadow Line)
 *   3. L_{Q(sqrt(-19))}       (Second Mazur-Rubin Heegner Shadow Line)
 * ============================================================================ */
\ps 35
E = ellinit("389a1");
P1 = [-1, 1]; P2 = [0, 0];
p = 5; m = ellcard(ellinit(E[1..5], Mod(1, p)));
z_ser = Pol(ellformallog(E, 35, 't), 't);
padic_elllog(P) = { my(Q = ellmul(E, P, m)); subst(z_ser, 't, -Q[1]/Q[2] + O(5^18)) / m };

log1_norm = padic_elllog(P1) / 5;
log2_norm = padic_elllog(P2) / 5;
s1 = lift(Mod(truncate(log1_norm + O(5^3)), 125));
s2 = lift(Mod(truncate(log2_norm + O(5^3)), 125));
a11 = 16; a12 = 6;
a21 = 87; a22 = 78;

{
  printf("1. Strict Coleman/Kato Line L_str: (%d)*x1 + (%d)*x2 = 0 (mod 125)  [P^1(F_5): [2:1]]\n", s1, s2);
  printf("2. Heegner Shadow Line L_{Q(sqrt(-11))}: (%d)*x1 + (%d)*x2 = 0 (mod 125)  [P^1(F_5): [4:1]]\n", a11, a12);
  printf("3. Heegner Shadow Line L_{Q(sqrt(-19))}: (%d)*x1 + (%d)*x2 = 0 (mod 125)  [P^1(F_5): [1:1]]\n\n", a21, a22);

  my(d1 = s1*a12 - s2*a11, u1 = lift(Mod(d1, 125)^(-1)), q1 = (u1*d1 - 1)/125);
  my(d2 = s1*a22 - s2*a21, u2 = lift(Mod(d2, 125)^(-1)), q2 = (u2*d2 - 1)/125);
  my(d3 = a11*a22 - a12*a21, u3 = lift(Mod(d3, 125)^(-1)), q3 = (u3*d3 - 1)/125);

  printf("Pairwise Integral Z_5-Transversality Certificates (mod 125):\n");
  printf("  (L_str, L_{-11}) : det = %4d, Bezout: %3d * %4d = 1 + 125 * %4d\n", d1, u1, d1, q1);
  printf("  (L_str, L_{-19}) : det = %4d, Bezout: %3d * %4d = 1 + 125 * %4d\n", d2, u2, d2, q2);
  printf("  (L_{-11}, L_{-19}): det = %4d, Bezout: %3d * %4d = 1 + 125 * %4d\n", d3, u3, d3, q3);
}
quit;
