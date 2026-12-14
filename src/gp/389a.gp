\\ 389a1 : y^2 + y = x^3 + x^2 - 2x  (smallest conductor with rank 2)
default(realprecision, 38);
E = ellinit([0,1,1,-2,0]);
print("conductor = ", ellglobalred(E)[1]);

\\ --- analytic side ---
ar = ellanalyticrank(E);
print("analytic rank = ", ar[1], "   L^(r)(E,1)/r! = ", ar[2]);
Lpp = 2*ar[2];                      \\ L''(E,1)
print("L''(E,1) = ", Lpp);

\\ --- algebraic side: rank via 2-descent + generators ---
R = ellrank(E);
print("ellrank -> [r_lower, r_upper(2-Selmer bound), s, pts] = ", R[1..3]);
P = ellsaturation(E, R[4], 100);
print("generators = ", P);
Reg = matdet(ellheightmatrix(E, P));
print("regulator = ", Reg);

\\ --- BSD prediction for |Sha| ---
Om  = E.omega[1] * (if (E.disc > 0, 2, 1));   \\ real period (times #components)
tam = elltamagawa(E);
tor = elltors(E)[1];
sha = (Lpp/2) * tor^2 / (Om * Reg * tam);
print("Omega = ", Om, "  Tamagawa = ", tam, "  #tors = ", tor);
print("BSD-predicted |Sha| = ", sha);

\\ --- first rung of the 'ladder': n-admissible primes l (Bertolini-Darmon / W. Zhang)
\\ l ∤ Np,  p ∤ l^2-1,  a_l ≡ ±(l+1) mod p^n   (level-raising condition)
adm(p, n, B) = {
  my(L = List(), q = p^n);
  forprime(l = 3, B,
    if (l == 389 || l == p, next);
    if ((l^2-1) % p == 0, next);
    my(a = ellap(E, l));
    if ((a - (l+1)) % q == 0 || (a + (l+1)) % q == 0, listput(L, [l, a])));
  Vec(L);
}
{
foreach([[3,1],[3,2],[5,1],[5,2],[7,1]], t,
  my(v = adm(t[1], t[2], 20000));
  printf("p=%d n=%d : %d admissible primes < 20000, first: %s\n",
         t[1], t[2], #v, v[1..min(6,#v)]));
}
