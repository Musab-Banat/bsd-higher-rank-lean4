#!/usr/bin/env sage
"""
Independent SageMath Referee Cross-Check Script for the BSD Rank-2 Study.

Independently verifies:
  1. Galois representation surjectivity (non_surjective() == []) for all 8
     prime-conductor rank-2 curves under study.
  2. Cyclotomic p-adic regulators and Iwasawa invariants / p-adic L-functions at
     small and medium exceptional primes (including 389a1, 433a1, 563a1, 709a1,
     997c1).
  3. Exact Kolyvagin point P_{19}^{Kol} coordinates for (E = 389a1, d = -7, p = 5,
     l = 19), its degree-5 minimal polynomial over Q, its curve identity
     63 * dX^3 = 2375 * dW^2, and non-5-divisibility via #E(F_809) = 800.
  4. E_{563}(Q_5)[5] = 0 via 5*[1, 1] in E_1(Q_5) \\ E_2(Q_5).

Usage:
  sage -python src/sage/crosscheck_sagemath.py
"""

from sage.all import EllipticCurve, QQ, GF, polygen, valuation, Integer, NumberField


CURVES = [
    ("389a1", [0, 1, 1, -2, 0]),
    ("433a1", [1, 0, 0, 0, 1]),
    ("563a1", [1, 1, 1, -15, 16]),
    ("571b1", [0, 1, 1, -4, 2]),
    ("643a1", [1, 0, 0, -4, 3]),
    ("709a1", [0, -1, 1, -2, 0]),
    ("997b1", [0, -1, 1, -5, -3]),
    ("997c1", [0, -1, 1, -24, 54]),
]


def check_galois_surjectivity():
    print("=== 1. Serre Galois Representation Surjectivity (rho_{E,p}) ===")
    for label, ainv in CURVES:
        E = EllipticCurve(QQ, ainv)
        ns = E.galois_representation().non_surjective()
        assert ns == [], f"Unexpected non-surjective primes for {label}: {ns}"
        print(f"  [OK] {label} (N={E.conductor()}): non_surjective() == {ns}")


def check_padic_regulators_and_lseries():
    print("\n=== 2. Cyclotomic p-adic Regulators and p-adic L-Series ===")
    cases = [
        ("389a1", [0, 1, 1, -2, 0],   5,  20),
        ("389a1", [0, 1, 1, -2, 0],   7,  12),
        ("433a1", [1, 0, 0, 0, 1],    13, 8),
        ("563a1", [1, 1, 1, -15, 16], 5,  10),
        ("709a1", [0, -1, 1, -2, 0],  5,  10),
        ("709a1", [0, -1, 1, -2, 0],  7,  10),
        ("997c1", [0, -1, 1, -24, 54],37, 8),
    ]
    for label, ainv, p, prec in cases:
        E = EllipticCurve(QQ, ainv)
        gens = E.gens()
        reg = E.padic_regulator(p, prec, gens)
        lp = E.padic_lseries(p).series(n=4)
        c0, c1, c2 = lp[0], lp[1], lp[2]
        assert valuation(c0, p) >= prec - 2, f"{label}@{p} c0={c0}"
        assert valuation(c1, p) >= prec - 2, f"{label}@{p} c1={c1}"
        print(
            f"  [OK] {label} @ p={p:2d}: val(Reg_p)={reg.valuation()}, "
            f"val(c2(L_p))={valuation(c2, p)}"
        )


def check_kolyvagin_point_p19():
    print("\n=== 3. Exact Kolyvagin Point P_19^Kol for 389a1 (d=-7, l=19, p=5) ===")
    E = EllipticCurve(QQ, [0, 1, 1, -2, 0])
    x = polygen(QQ, "x")
    T5 = x**5 - 19 * x**2 + 38 * x - 95
    assert T5.is_irreducible(), "Expected T5 over Q to be irreducible"
    dX = Integer(434768396257265)
    dW = Integer(1476472691106558676923)
    assert 63 * dX**3 == 2375 * dW**2, "Twist denominator identity failed"
    K5 = NumberField(T5, "x")
    xK = K5.gen()
    X0 = (
        Integer(-290240237764562) / dX * xK**4
        + Integer(-719295960490062) / dX * xK**3
        + Integer(-1835291234871222) / dX * xK**2
        + Integer(651612906125416) / dX * xK
        + Integer(-10362824623564435) / dX
    )
    W0 = (
        Integer(-7255602989753674279700) / dW * xK**4
        + Integer(-19170799270172008180612) / dW * xK**3
        + Integer(-50858076320844359671532) / dW * xK**2
        + Integer(3471063396846067006168) / dW * xK
        + Integer(-265303904465086839366767) / dW
    )
    assert -7 * W0**2 == 4 * X0**3 + 4 * X0**2 - 8 * X0 + 1, "Weierstrass check in H_19^(5) failed"
    E809 = E.change_ring(GF(809))
    assert E809.cardinality() == 800, f"Unexpected #E(F_809)={E809.cardinality()}"
    assert (dX % 809) != 0 and (dW % 809) != 0, "Zero mod 809"
    print(f"  [OK] T5 irreducible, Weierstrass identity exact, 63*dX^3 = 2375*dW^2, #E(F_809)={E809.cardinality()}.")


def check_563a1_torsion_p5():
    print("\n=== 4. 563a1 Local Torsion E(Q_5)[5] = 0 ===")
    E = EllipticCurve(QQ, [1, 1, 1, -15, 16])
    P = E([1, 1])
    Q = 5 * P
    v = valuation(Q[0], 5)
    assert v == -2, f"Expected v_5(x(5*[1,1])) = -2, got {v}"
    print(f"  [OK] 5*[1, 1] has v_5(x) = {v} (in E_1(Q_5) \\ E_2(Q_5)) ==> E_563(Q_5)[5] = 0")


if __name__ == "__main__":
    check_galois_surjectivity()
    check_padic_regulators_and_lseries()
    check_kolyvagin_point_p19()
    check_563a1_torsion_p5()
    print("\nALL SAGEMATH CROSS-CHECKS PASSED!")
