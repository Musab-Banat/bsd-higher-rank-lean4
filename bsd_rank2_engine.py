#!/usr/bin/env python3
"""
Computational Laboratory for Auditing & Executing BSD Rank-2 Methodologies.
Curves studied:
  - 389a1: y^2 + y = x^3 + x^2 - 2x  (Conductor N = 389, minimal Rank-2 curve over Q)
"""

from fractions import Fraction
import math
from decimal import Decimal, getcontext

getcontext().prec = 50


class EllipticCurveQ:
    """Exact arithmetic on y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6 over Q."""

    def __init__(self, a1, a2, a3, a4, a6, label=""):
        self.a1 = Fraction(a1)
        self.a2 = Fraction(a2)
        self.a3 = Fraction(a3)
        self.a4 = Fraction(a4)
        self.a6 = Fraction(a6)
        self.label = label

        self.b2 = self.a1**2 + 4 * self.a2
        self.b4 = 2 * self.a4 + self.a1 * self.a3
        self.b6 = self.a3**2 + 4 * self.a6
        self.b8 = (
            self.a1**2 * self.a6
            + 4 * self.a2 * self.a6
            - self.a1 * self.a3 * self.a4
            + self.a2 * self.a3**2
            - self.a4**2
        )
        self.c4 = self.b2**2 - 24 * self.b4
        self.c6 = -self.b2**3 + 36 * self.b2 * self.b4 - 216 * self.b6
        self.disc = (
            -self.b2**2 * self.b8
            - 8 * self.b4**3
            - 27 * self.b6**2
            + 9 * self.b2 * self.b4 * self.b6
        )

    def is_on_curve(self, P):
        if P is None:
            return True
        x, y = P
        lhs = y**2 + self.a1 * x * y + self.a3 * y
        rhs = x**3 + self.a2 * x**2 + self.a4 * x + self.a6
        return lhs == rhs

    def neg(self, P):
        if P is None:
            return None
        x, y = P
        return (x, -y - self.a1 * x - self.a3)

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2 and y1 + y2 + self.a1 * x2 + self.a3 == 0:
            return None
        if P == Q:
            denom = 2 * y1 + self.a1 * x1 + self.a3
            if denom == 0:
                return None
            lam = (3 * x1**2 + 2 * self.a2 * x1 + self.a4 - self.a1 * y1) / denom
            nu = (-x1**3 + self.a4 * x1 + 2 * self.a6 - self.a3 * y1) / denom
        else:
            lam = (y2 - y1) / (x2 - x1)
            nu = (y1 * x2 - y2 * x1) / (x2 - x1)
        x3 = lam**2 + self.a1 * lam - self.a2 - x1 - x2
        y3 = -(lam + self.a1) * x3 - nu - self.a3
        return (x3, y3)

    def mul(self, n, P):
        if n == 0 or P is None:
            return None
        if n < 0:
            return self.neg(self.mul(-n, P))
        result = None
        cur = P
        while n > 0:
            if n & 1:
                result = self.add(result, cur)
            cur = self.add(cur, cur)
            n >>= 1
        return result

    def naive_height(self, P):
        if P is None:
            return 0.0
        x = P[0]
        return math.log(max(abs(x.numerator), abs(x.denominator)))

    def canonical_height(self, P, steps=9):
        """Tate's telescoping limit h_hat(P) = lim 4^-n h(2^n P) using exact fractions."""
        Q = P
        for _ in range(steps):
            Q = self.add(Q, Q)
            if Q is None:
                return 0.0
        return self.naive_height(Q) / (4**steps)

    def height_pairing(self, P, Q, steps=8):
        """<P, Q> = (h_hat(P + Q) - h_hat(P) - h_hat(Q)) / 2  (Cremona/BSD normalization: h_hat(P) = <P,P>)."""
        hPQ = self.canonical_height(self.add(P, Q), steps=steps)
        hP = self.canonical_height(P, steps=steps)
        hQ = self.canonical_height(Q, steps=steps)
        return 0.5 * (hPQ - hP - hQ)


def count_points_mod_p(a1, a2, a3, a4, a6, p):
    """Exact #E(F_p) including point at infinity."""
    if p == 2:
        cnt = 1
        for x in range(2):
            for y in range(2):
                if (y * y + a1 * x * y + a3 * y - (x**3 + a2 * x * x + a4 * x + a6)) % 2 == 0:
                    cnt += 1
        return cnt
    # Complete the square: (2y + a1*x + a3)^2 = 4x^3 + b2*x^2 + 2*b4*x + b6
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (2 * a4 + a1 * a3) % p
    b6 = (a3 * a3 + 4 * a6) % p
    cnt = 1
    half = (p - 1) // 2
    for x in range(p):
        rhs = (4 * pow(x, 3, p) + b2 * x * x + 2 * b4 * x + b6) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, half, p) == 1:
            cnt += 2
    return cnt


if __name__ == "__main__":
    E = EllipticCurveQ(0, 1, 1, -2, 0, label="389a1")
    print(f"Curve {E.label}: discriminant = {E.disc}")
    P1 = (Fraction(-1), Fraction(1))
    P2 = (Fraction(0), Fraction(0))
    assert E.is_on_curve(P1) and E.is_on_curve(P2)
    h11 = E.canonical_height(P1, steps=8)
    h22 = E.canonical_height(P2, steps=8)
    h12 = 0.5 * (E.canonical_height(E.add(P1, P2), steps=8) - h11 - h22)
    reg = h11 * h22 - h12 * h12
    print(f"h_hat(P1) = {h11:.12f}")
    print(f"h_hat(P2) = {h22:.12f}")
    print(f"<P1, P2>  = {h12:.12f}")
    print(f"Regulator = {reg:.12f}")
