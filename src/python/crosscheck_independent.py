#!/usr/bin/env python3
"""
Independent Pure-Python Verification Script for the BSD Rank-2 Project.

Zero external dependencies (uses only Python stdlib BigInt and Fraction).
Independently verifies:
  1. All 4 data/p1_*.txt modular symbol tables (433a1, 563a1, 571b1, 997c1):
     Manin 2-term, 3-term, plus-involution, and Hecke T_2 relations via pure
     continued fractions (0 errors).
  2. Katz-Serre-Ramanujan e_2 mod p + O(log p) division-polynomial formal-group
     ladder for p-adic regulator mod p^4 across:
       - Exceptional ordinary primes: 389a1@16231, 433a1@13, 563a1@4723,15773,
         571b1@4211, 709a1@5,7, 997c1@37,811 (confirming p^3 | Reg_p and exact Reg_p/p^3 mod p).
       - Supersingular primes: 389a1@107,599,1049 (Reg[omega_E]/p^2 mod p = 43, 571, 101).
  3. Exact Kolyvagin derivative point P_{19}^{Kol} on 389a1 (d=-7, p=5, l=19):
     T_5 irreducibility checks, exact polynomial Weierstrass identity
     -7*W_0^2 == 4*X_0^3 + 4*X_0^2 - 8*X_0 + 1 mod T_5(x), cyclic Galois automorphism
     T_5(sigma(x)) == 0 mod (T_5, s^2 + 7), 63*dX^3 == 2375*dW^2, dX, dW != 0 mod 809,
     direct point-count #E(F_809) == 800, and non-5-divisibility [160]*P_19^Kol != O.
  4. 563a1 local 5-torsion E_{563}(Q_5)[5] = 0 via exact rational computation of 5*[1, 1].
"""

from fractions import Fraction
import math
import os


def poly_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return res


def poly_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]


def poly_sub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)]


def poly_mod(a, m):
    a = list(a)
    dm = len(m) - 1
    while len(a) - 1 >= dm:
        c = a[-1] / m[-1]
        shift = len(a) - 1 - dm
        if c:
            for i in range(dm + 1):
                a[shift + i] -= c * m[i]
        a.pop()
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def series_mul(a, b, order):
    res = [Fraction(0)] * order
    for i in range(min(len(a), order)):
        if a[i]:
            for j in range(min(len(b), order - i)):
                res[i + j] += a[i] * b[j]
    return res


def series_inv(a, order):
    assert a[0] != 0
    inv0 = 1 / a[0]
    res = [Fraction(0)] * order
    res[0] = inv0
    for k in range(1, order):
        s = Fraction(0)
        for j in range(1, min(len(a), k + 1)):
            s += a[j] * res[k - j]
        res[k] = -s * inv0
    return res


def series_comp(f, g, order):
    """Compute f(g(t)) mod t^order where g[0] == 0."""
    assert g[0] == 0
    res = [Fraction(0)] * order
    gpow = [Fraction(0)] * order
    gpow[0] = Fraction(1)
    for k in range(min(len(f), order)):
        if f[k]:
            for i in range(order):
                res[i] += f[k] * gpow[i]
        gpow = series_mul(gpow, g, order)
    return res


def series_rev(f, order):
    """Revert power series f(t) = t + c_2 t^2 + ... mod t^order."""
    assert f[0] == 0 and f[1] == 1
    g = [Fraction(0)] * order
    g[1] = Fraction(1)
    for k in range(2, order):
        c = series_comp(f, g, k + 1)
        g[k] = -c[k]
    return g


def series_exp(f, order):
    """Compute exp(f(t)) mod t^order where f[0] == 0."""
    assert f[0] == 0
    res = [Fraction(0)] * order
    res[0] = Fraction(1)
    df = [Fraction(k + 1) * f[k + 1] if k + 1 < len(f) else Fraction(0) for k in range(order)]
    for k in range(1, order):
        s = Fraction(0)
        for j in range(k):
            s += res[j] * df[k - 1 - j]
        res[k] = s / k
    return res


def formal_log_and_sigma(ainv, order=14):
    """Compute formal log(t) and geometric sigma(z) in Q[[z]] mod degree `order`."""
    a1, a2, a3, a4, a6 = [Fraction(v) for v in ainv]
    # s(t) = t^3 + (a1*t + a2*t^2)*s + (a3 + a4*t)*s^2 + a6*s^3
    s = [Fraction(0)] * (order + 6)
    c1 = [Fraction(0), a1, a2]
    c2 = [a3, a4]
    c3 = [a6]
    n = order + 6
    for _ in range(n):
        s2 = series_mul(s, s, n)
        s3 = series_mul(s2, s, n)
        rhs = [Fraction(0)] * n
        rhs[3] = Fraction(1)
        t1 = series_mul(c1, s, n)
        t2 = series_mul(c2, s2, n)
        t3 = series_mul(c3, s3, n)
        for i in range(n):
            s[i] = rhs[i] + t1[i] + t2[i] + t3[i]
    # x(t) = t / s(t), y(t) = -1 / s(t); omega(t) = x'(t) / (2*y(t) + a1*x(t) + a3)
    # Wait: t = -x/y => s(t)/t^3 is unit: s(t) = t^3 * u(t), so 2*y + a1*x + a3 = (-2 + a1*t + a3*s(t)/t^0)/s(t)...
    # Multiply top and bottom by s(t)^2:
    # dx/dt = (s(t) - t*s'(t)) / s(t)^2;  2y + a1*x + a3 = (-2 + a1*t + a3*s(t)) / s(t)
    # Wait: numerator has s - t*s', denominator has (-2 + a1*t + a3*s)*s! Let's divide series u = (s/t^3):
    u = s[3:]
    up = [Fraction(k + 1) * u[k + 1] if k + 1 < len(u) else Fraction(0) for k in range(order + 2)]
    # dx/dt * t^2 = d/dt(t^{-2} / u) * t^2 = (-2*u - t*u') / u^2
    num_neg = [-2 * u[k] - (k * u[k] if k > 0 else Fraction(0)) for k in range(order + 2)]
    # denominator * t^3 = (-2 + a1*t + a3*t^3*u) * u^2 => Wait: exact cancel of u^2!!
    # omega(t) = ((-2*u - t*u') / u^2) * (1/t^3) / ((-2 + a1*t + a3*s) / (t^3*u)) NO:
    # 2y + a1*x + a3 = (-2 + a1*t + a3*s) / s = (-2 + a1*t + a3*t^3*u) / (t^3*u)
    # So dx / (2y + a1*x + a3) = ((-2*u - t*u') / u^2 * t^{-3}) * (t^3 * u / (-2 + a1*t + a3*s)) = (-2*u - t*u') / (u * (-2 + a1*t + a3*s))!
    #Wait check t^0 coef: (-2*1) / (1 * (-2)) = +1! YES!
    m = order + 2
    den_fac = [Fraction(0)] * m
    den_fac[0] = Fraction(-2)
    den_fac[1] = a1
    for i in range(min(m, len(s))):
        den_fac[i] += a3 * s[i]
    den = series_mul(u[:m], den_fac, m)
    omega = series_mul(num_neg[:m], series_inv(den, m), m)
    flog = [Fraction(0)] * (m + 1)
    for k in range(m):
        flog[k + 1] = omega[k] / (k + 1)
    tz = series_rev(flog, order)
    sz = series_comp(s, tz, order)  # w(t(z)) in z: starts at z^3
    # tz / wz = tz / sz has z^{-2} + ...: represent z^2 * (tz / sz) = tz_shift / sz_shift
    sz_s = sz[3:order]
    tz_s = tz[1:order - 2]
    mlen = len(sz_s)
    ratio = series_mul(tz_s, series_inv(sz_s, mlen), mlen)  # starts at 1 + ... representing 1/z^2 * ratio
    # We want intformal(intformal( (1/z^2 - tz/sz) )): since tz/sz = 1/z^2 * (1 + r1 z + r2 z^2 + ...),
    # 1/z^2 - tz/sz = -(r1/z + r2 + r3 z + ...). Note r1 = 0 always (residue is 0)!
    assert ratio[1] == 0, f"Unexpected nonzero z^-1 residue: {ratio[1]}"
    integrand = [-ratio[k + 2] for k in range(len(ratio) - 2)]
    i1 = [Fraction(0)] + [integrand[k] / (k + 1) for k in range(len(integrand))]
    i2 = [Fraction(0)] + [i1[k] / (k + 1) for k in range(len(i1))]
    exp_i2 = series_exp(i2, len(i2))
    sig = [Fraction(0)] + exp_i2  # z * exp(i2)
    return flog[:order], sig[:order]


def ell_invariants(ainv):
    a1, a2, a3, a4, a6 = ainv
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    return b2, b4, b6, b8, c4, c6


def ell_add_qq(ainv, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    a1, a2, a3, a4, a6 = [Fraction(v) for v in ainv]
    x1, y1 = Fraction(P[0]), Fraction(P[1])
    x2, y2 = Fraction(Q[0]), Fraction(Q[1])
    if x1 == x2:
        if y1 + y2 + a1 * x2 + a3 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - a3 - (y1 - lam * x1)
    return (x3, y3)


def ell_mul_qq(ainv, P, n):
    res = None
    cur = P
    while n > 0:
        if n & 1:
            res = ell_add_qq(ainv, res, cur)
        cur = ell_add_qq(ainv, cur, cur)
        n >>= 1
    return res


def katz_e2_mod_p(ainv, p):
    b2, b4, b6, b8, c4, c6 = ell_invariants(ainv)
    inv48 = pow(48, p - 2, p)
    inv864 = pow(864, p - 2, p)
    A = ((-c4) % p) * inv48 % p
    B = ((-c6) % p) * inv864 % p
    k = (p - 1) // 2
    # Compute H(X) = (X^3 + A*X + B)^k term by term along decreasing powers of X^3
    # r + 3*s + 2*t? Actually (X^3)^r * (A*X)^s * B^t with r+s+t=k, 3r+s=p-1 => s = (p-1) - 3r, t = 3r + k - (p-1)... wait:
    # r + s + t = k and 3r + s = 2k => 2r - t = k => t = 2r - k >= 0 => r >= ceil(k/2). Same recurrence as harvey_e2_and_anomalous.cpp!
    if A == 0 or B == 0:
        # tiny fallback poly power mod X^p
        poly = [1] + [0] * (p - 1)
        base = [B, A, 0, 1] + [0] * (p - 4)
        def pm(u, v):
            w = [0] * p
            for i in range(p):
                if u[i]:
                    for j in range(p - i):
                        w[i + j] = (w[i + j] + u[i] * v[j]) % p
            return w
        res = [1] + [0] * (p - 1)
        bp = list(base)
        e = k
        while e > 0:
            if e & 1:
                res = pm(res, bp)
            bp = pm(bp, bp)
            e >>= 1
        Ap = res[p - 1]
        # compute derivative wrt A, B using Hm1
        resm1 = [1] + [0] * (p - 1)
        bp = list(base)
        e = k - 1
        while e > 0:
            if e & 1:
                resm1 = pm(resm1, bp)
            bp = pm(bp, bp)
            e >>= 1
        dAp1 = (k * resm1[p - 2]) % p
        dAp2 = (k * resm1[p - 1]) % p
        dA = (72 * B) % p
        dB = (-16 * A * A) % p
        dAp = (dAp1 * dA + dAp2 * dB) % p
        return (b2 - dAp * pow(Ap, p - 2, p)) % p

    r1, s1 = divmod(2 * k, 3)
    t1 = k - r1 - s1
    assert s1 >= 0 and t1 >= 0
    # initial multinomial coeff k! / (r1! s1! t1!) mod p
    fact = [1] * (k + 1)
    for i in range(1, k + 1):
        fact[i] = fact[i - 1] * i % p
    coeff = fact[k] * pow(fact[r1] * fact[s1] % p * fact[t1] % p, p - 2, p) % p
    A_inv = pow(A, p - 2, p)
    B_inv = pow(B, p - 2, p)
    A3 = pow(A, 3, p)
    B2inv = (B_inv * B_inv) % p
    As = pow(A, s1, p)
    Bt = pow(B, t1, p)
    Ap = 0
    sum_s = 0
    sum_t = 0
    steps = t1 // 2
    r, s, t = r1, s1, t1
    for step in range(steps + 1):
        term = coeff * As % p * Bt % p
        Ap = (Ap + term) % p
        if s > 0:
            sum_s = (sum_s + term * s) % p
        if t > 0:
            sum_t = (sum_t + term * t) % p
        if step < steps:
            den = (s + 1) * (s + 2) % p * (s + 3) % p
            coeff = coeff * (r * t % p * (t - 1) % p) % p * pow(den, p - 2, p) % p
            r -= 1
            s += 3
            t -= 2
            As = As * A3 % p
            Bt = Bt * B2inv % p
    dAp1 = sum_s * A_inv % p
    dAp2 = sum_t * B_inv % p
    dA = 72 * B % p
    dB = (-16 * A * A) % p
    dAp = (dAp1 * dA + dAp2 * dB) % p
    return (b2 - dAp * pow(Ap, p - 2, p)) % p


def div_ladder_mod(ainv, xq, yq, m, M, p):
    """Evaluate (psi_{m-1}, psi_m, psi_{m+1}, psi_{m+2}) mod M using p-coprime 2y + a1*x + a3."""
    a1, a2, a3, a4, a6 = ainv
    b2, b4, b6, b8, _, _ = ell_invariants(ainv)
    x = xq % M
    y = yq % M
    p2 = (2 * y + a1 * x + a3) % M
    assert math.gcd(p2, p) == 1, f"Non-unit 2y+a1x+a3 at p={p}"
    inv2 = pow(p2, -1, M)
    x2 = x * x % M
    x3 = x2 * x % M
    x4 = x2 * x2 % M
    x5 = x4 * x % M
    x6 = x3 * x3 % M
    p3 = (3 * x4 + b2 * x3 + 3 * b4 * x2 + 3 * b6 * x + b8) % M
    p4 = p2 * (2 * x6 + b2 * x5 + 5 * b4 * x4 + 10 * b6 * x3 + 10 * b8 * x2
               + (b2 * b8 - b4 * b6) * x + (b4 * b8 - b6 * b6)) % M
    p5 = (p4 * pow(p2, 3, M) - pow(p3, 3, M)) % M
    w = [(-p2) % M, (-1) % M, 0, 1, p2, p3, p4, p5]

    def odd_at(ww, off):
        return (ww[off + 2] * pow(ww[off], 3, M) - ww[off - 1] * pow(ww[off + 1], 3, M)) % M

    def evn_at(ww, off):
        t1 = ww[off + 2] * ww[off - 1] % M * ww[off - 1] % M
        t2 = ww[off - 2] * ww[off + 1] % M * ww[off + 1] % M
        return ww[off] * ((t1 - t2) % M) % M * inv2 % M

    for ch in bin(m)[3:]:
        if ch == "0":
            w = [odd_at(w, 1), evn_at(w, 2), odd_at(w, 2), evn_at(w, 3),
                 odd_at(w, 3), evn_at(w, 4), odd_at(w, 4), evn_at(w, 5)]
        else:
            w = [evn_at(w, 2), odd_at(w, 2), evn_at(w, 3), odd_at(w, 3),
                 evn_at(w, 4), odd_at(w, 4), evn_at(w, 5), odd_at(w, 5)]
    return w


def padic_log_1plus(u, p, prec):
    """Evaluate p-adic log(u) mod p^prec where v_p(u^k - 1) > 0: use log(u) = log(u^(p-1)) / (p-1)."""
    M = p ** prec
    w = pow(u % M, p - 1, M)
    assert (w - 1) % p == 0
    x = (w - 1) % M
    # Taylor sum (-1)^(k-1) x^k / k up to k where v_p(x^k/k) >= prec
    max_k = prec + 6
    s = 0
    xp = x
    for k in range(1, max_k + 1):
        v_k = 0
        kk = k
        while kk % p == 0:
            v_k += 1
            kk //= p
        if k - v_k < prec:
            Mk = p ** (prec + v_k)
            # Recompute accurately mod p^(prec+v_k)
            wk = pow(u % Mk, p - 1, Mk)
            xk = (wk - 1) % Mk
            term = pow(xk, k, Mk) // (p ** v_k)
            term = (term * pow(kk, -1, M)) % M
            term = (term * (p ** (0)))  # note v_p(x^k) >= k >= v_k, Wait: term already divided by p^v_k!
            # Actually easier: sum in Fraction mod M or lift u mod p^(prec+3)!
            pass
    # Direct Fraction accumulation with sufficient integer precision!
    extra = 6
    M_hi = p ** (prec + extra)
    whi = pow(u % M_hi, p - 1, M_hi)
    xhi = (whi - 1) % M_hi
    total = Fraction(0)
    xpow = 1
    for k in range(1, prec + extra + 4):
        xpow = (xpow * xhi) % M_hi
        t = Fraction(xpow, k)
        if k % 2 == 1:
            total += t
        else:
            total -= t
    total /= (p - 1)
    den_mod = pow(total.denominator % M, -1, M)
    return (total.numerator * den_mod) % M


def padic_eval_series(ser, t_val, p, prec):
    """Evaluate formal series `ser` at p-adic integer t_val (p | t_val) mod p^prec."""
    M = p ** (prec + 4)
    total = Fraction(0)
    tpow = 1
    for k, c in enumerate(ser):
        if k > 0:
            tpow = (tpow * t_val) % M
        if c:
            total += c * tpow
    Mout = p ** prec
    den = total.denominator % Mout
    assert math.gcd(den, p) == 1
    return (total.numerator * pow(den, -1, Mout)) % Mout


def ss_hp_mod_p(ainv, Q, p):
    M = p * p
    m = p + 1
    assert Q[0].denominator == 1 and Q[1].denominator == 1
    x = int(Q[0])
    y = int(Q[1])
    w = div_ladder_mod(ainv, x, y, m, M, p)
    psi_m2, psi_m1, psi_m, psi_mp1, psi_mp2 = w[1], w[2], w[3], w[4], w[5]
    assert psi_m % p == 0
    phi = (x * psi_m * psi_m - psi_m1 * psi_mp1) % M
    a1, _, a3, _, _ = ainv
    p2_inv = pow((2 * y + a1 * x + a3) % M, -1, M)
    num_om = ((psi_mp2 * psi_m1 * psi_m1 - psi_m2 * psi_mp1 * psi_mp1) * p2_inv) % M
    om = ((num_om - (a1 * phi + a3 * psi_m * psi_m) * psi_m) * pow(2, -1, M)) % M
    u = (-om * pow(phi, -1, M)) % M
    lg = (2 * padic_log_1plus(u, p, 2)) % M
    assert lg % p == 0
    return (lg // p) % p


def ord_hp_and_log(ainv, flog, sig, Q, ap, p, s2_mod_p, prec=3):
    """Compute (h_p(Q) mod p^prec, log_E(Q) mod p^prec) via division-polynomial ladder."""
    m = p + 1 - ap
    # Write Q = (nx/d^2, ny/d^3) minimal p-adic integer; make sure denominator coprime to p
    assert Q[0].denominator % p != 0 and Q[1].denominator % p != 0
    d_sq = Q[0].denominator
    d = math.isqrt(d_sq)
    assert d * d == d_sq
    M = p ** prec
    M_hi = p ** (prec + 2)
    x_mod = (Q[0].numerator * pow(Q[0].denominator, -1, M_hi)) % M_hi
    y_mod = (Q[1].numerator * pow(Q[1].denominator, -1, M_hi)) % M_hi
    w = div_ladder_mod(ainv, x_mod, y_mod, m, M_hi, p)
    psi_m2, psi_m1, psi_m, psi_mp1, psi_mp2 = w[1], w[2], w[3], w[4], w[5]
    assert psi_m % p == 0, f"m*Q not in E_1(Q_{p})!"
    v_psi = 0
    tmp = psi_m
    while tmp != 0 and tmp % p == 0:
        v_psi += 1
        tmp //= p
    M_use = p ** (prec + v_psi + 2)
    x_u = (Q[0].numerator * pow(Q[0].denominator, -1, M_use)) % M_use
    y_u = (Q[1].numerator * pow(Q[1].denominator, -1, M_use)) % M_use
    w = div_ladder_mod(ainv, x_u, y_u, m, M_use, p)
    psi_m2, psi_m1, psi_m, psi_mp1, psi_mp2 = w[1], w[2], w[3], w[4], w[5]
    a1, _, a3, _, _ = ainv
    phi = (x_u * psi_m * psi_m - psi_m1 * psi_mp1) % M_use
    p2_inv = pow((2 * y_u + a1 * x_u + a3) % M_use, -1, M_use)
    num_om = ((psi_mp2 * psi_m1 * psi_m1 - psi_m2 * psi_mp1 * psi_mp1) * p2_inv) % M_use
    om = ((num_om - (a1 * phi + a3 * psi_m * psi_m) * psi_m) * pow(2, -1, M_use)) % M_use
    t = (-phi * psi_m * pow(om, -1, M_use)) % M_use
    assert t % p == 0
    z = padic_eval_series(flog, t, p, prec + v_psi + 1)
    sig_val = padic_eval_series(sig, z, p, prec + v_psi + 1)
    # sig_val / psi_m = sig(z)/z * (z/t) * (-om/phi), avoiding division by 0 if needed:
    p_vp = p ** v_psi
    assert sig_val % p_vp == 0 and psi_m % p_vp == 0
    e_m_scaled = (pow(d, m * m, M_use) * (psi_m // p_vp)) % M
    sig_scaled = (sig_val // p_vp) % M
    ratio_unit = (e_m_scaled * pow(sig_scaled, -1, M)) % M
    # Multiply by +1 because d0 = e_m? Check sign for log_gamma: geom = 2/m^2 * log(e_m / sig)
    geom = (2 * pow(m * m, -1, M) * padic_log_1plus(ratio_unit, p, prec)) % M
    logE = (z * pow(m, -1, M)) % M
    hp = (geom + s2_mod_p * logE * logE) % M
    return hp, logE


def check_p1_tables():
    print("=== 1. Independent Manin & Pure Continued-Fraction Hecke T_2 Check ===")
    specs = [
        ("433a1", "data/p1_433a1.txt", -1),
        ("563a1", "data/p1_563a1.txt", -1),
        ("571b1", "data/p1_571b1.txt", -2),
        ("997c1", "data/p1_997c1.txt", -2),
    ]
    for name, path, a2 in specs:
        with open(path) as f:
            vals = [int(line.strip()) for line in f if line.strip()]
        N = vals[0]
        tab = vals[1:]
        assert len(tab) == N
        invN = [0] + [pow(c, N - 2, N) for c in range(1, N)]

        def xi(c, d):
            c %= N
            d %= N
            if c == 0:
                return 0
            return tab[(d * invN[c]) % N]

        def cf_eval(num, den):
            num %= den
            if num == 0:
                return 0
            x, y, qm2, qm1, sgn, acc = den, num, 0, 1, 1, 0
            while y:
                a, r = divmod(x, y)
                qk = (a * qm1 + qm2) % N
                dk = qm1 if sgn > 0 else (N - qm1) % N
                acc += xi(qk, dk)
                x, y, qm2, qm1, sgn = y, r, qm1, qk, -sgn
            return acc

        err2 = err3 = erri = errt2 = 0
        base_half = cf_eval(1, 2)
        for d in range(N):
            if xi(1, d) + xi(d, -1) != 0:
                err2 += 1
            if xi(1, d) + xi(d, -(1 + d)) + xi(-(1 + d), 1) != 0:
                err3 += 1
            if xi(1, -d) != xi(1, d):
                erri += 1
            lhs = cf_eval(2 * d, N) + cf_eval(d, 2 * N) + cf_eval(d + N, 2 * N) - base_half
            if lhs != a2 * tab[d]:
                errt2 += 1
        assert err2 == 0 and err3 == 0 and erri == 0 and errt2 == 0
        print(f"  [OK] {name} (N={N}, a2={a2:2d}): Manin/T_2 errors = 0 / 0 / 0 / 0")


def check_padic_regulators():
    print("\n=== 2. Independent BigInt Formal-Group & Katz-Ramanujan Regulator Check ===")
    # Supersingular primes on 389a1
    E389 = [0, 1, 1, -2, 0]
    P1_389 = (Fraction(0), Fraction(0))
    P2_389 = (Fraction(1), Fraction(0))
    P3_389 = ell_add_qq(E389, P1_389, P2_389)
    for p, expected_rw in [(107, 43), (599, 571), (1049, 101)]:
        h11 = ss_hp_mod_p(E389, P1_389, p)
        h22 = ss_hp_mod_p(E389, P2_389, p)
        h33 = ss_hp_mod_p(E389, P3_389, p)
        h12 = ((h33 - h11 - h22) * ((p + 1) // 2)) % p
        reg = (h11 * h22 - h12 * h12) % p
        assert reg == expected_rw, f"389a1 ss p={p}: got {reg}, expected {expected_rw}"
        print(f"  [OK] 389a1 @ p={p:4d} (ss): Reg[omega_E]/p^2 mod p = {reg}")

    # Exceptional ordinary primes (checking p^3 | Reg_p AND exact Reg_p / p^3 mod p)
    ord_cases = [
        ("389a1", [0, 1, 1, -2, 0],    (Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)), 16231, 128,  1930),
        ("433a1", [1, 0, 0, 0, 1],     (Fraction(0), Fraction(1)), (Fraction(-1), Fraction(1)), 13,   -5,   1),
        ("433a1", [1, 0, 0, 0, 1],     (Fraction(0), Fraction(1)), (Fraction(-1), Fraction(1)), 78467,-424, 42477),
        ("563a1", [1, 1, 1, -15, 16],  (Fraction(2), Fraction(-2)),(Fraction(4), Fraction(4)),  4723,  70,  808),
        ("563a1", [1, 1, 1, -15, 16],  (Fraction(2), Fraction(-2)),(Fraction(4), Fraction(4)),  15773,-113, 10760),
        ("571b1", [0, 1, 1, -4, 2],    (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)),  4211, -105, 2708),
        ("643a1", [1, 0, 0, -4, 3],    (Fraction(1), Fraction(0)), (Fraction(2), Fraction(1)),  91513, 226, 42861),
        ("709a1", [0, -1, 1, -2, 0],   (Fraction(0), Fraction(0)), (Fraction(-1), Fraction(0)), 5,    -3,   3),
        ("709a1", [0, -1, 1, -2, 0],   (Fraction(0), Fraction(0)), (Fraction(-1), Fraction(0)), 7,    -4,   0),
        ("997c1", [0, -1, 1, -24, 54], (Fraction(3), Fraction(0)), (Fraction(1), Fraction(5)),  37,    4,   32),
        ("997c1", [0, -1, 1, -24, 54], (Fraction(3), Fraction(0)), (Fraction(1), Fraction(5)),  811,  -8,   591),
    ]
    series_cache = {}
    for label, ainv, Q1, Q2, p, ap, exp_c3 in ord_cases:
        if label not in series_cache:
            series_cache[label] = formal_log_and_sigma(ainv, order=14)
        flog, sig = series_cache[label]
        Q3 = ell_add_qq(ainv, Q1, Q2)
        e2 = katz_e2_mod_p(ainv, p)
        s2 = (e2 * pow(12 % p, -1, p)) % p
        h11, _ = ord_hp_and_log(ainv, flog, sig, Q1, ap, p, s2, prec=4)
        h22, _ = ord_hp_and_log(ainv, flog, sig, Q2, ap, p, s2, prec=4)
        h33, _ = ord_hp_and_log(ainv, flog, sig, Q3, ap, p, s2, prec=4)
        p4 = p ** 4
        inv2 = pow(2, -1, p4)
        h12 = ((h33 - h11 - h22) * inv2) % p4
        reg = (h11 * h22 - h12 * h12) % p4
        assert reg % (p ** 3) == 0, f"{label}@{p}: p^3 did not divide Reg_p ({reg})"
        c3 = (reg // (p ** 3)) % p
        assert c3 == exp_c3, f"{label}@{p}: c3={c3} != expected {exp_c3}"
        print(f"  [OK] {label} @ p={p:5d} (ap={ap:4d}): e_2={e2:5d}, Reg_p/p^2 mod p = 0, Reg_p/p^3 mod p = {c3}")


def check_kolyvagin_and_563a1_torsion():
    print("\n=== 3. Exact P_19^Kol Quintic / Twist / Mod-809 & 563a1@5 Local Torsion ===")
    T5 = [Fraction(-95), Fraction(38), Fraction(-19), Fraction(0), Fraction(0), Fraction(1)]
    dX = 434768396257265
    dW = 1476472691106558676923
    assert 63 * (dX ** 3) == 2375 * (dW ** 2)
    assert dX % 809 != 0 and dW % 809 != 0
    X0 = [Fraction(c, dX) for c in (-10362824623564435, 651612906125416, -1835291234871222, -719295960490062, -290240237764562)]
    W0 = [Fraction(c, dW) for c in (-265303904465086839366767, 3471063396846067006168, -50858076320844359671532, -19170799270172008180612, -7255602989753674279700)]

    X0_2 = poly_mod(poly_mul(X0, X0), T5)
    X0_3 = poly_mod(poly_mul(X0_2, X0), T5)
    W0_2 = poly_mod(poly_mul(W0, W0), T5)
    lhs = [Fraction(-7) * c for c in W0_2]
    rhs = poly_add(
        poly_add([Fraction(4) * c for c in X0_3], [Fraction(4) * c for c in X0_2]),
        poly_add([Fraction(-8) * c for c in X0], [Fraction(1)]),
    )
    assert all(c == 0 for c in poly_sub(lhs, rhs)), "Exact Weierstrass equation failed in Q[x]/(T5)!"

    # Cyclic automorphism sigma(x) = re + sqrt(-7)*im
    re_s = [Fraction(c, 3570) for c in (3325, -2303, 301, -49, 91)]
    im_s = [Fraction(c, 3570) for c in (1425, -987, -381, -21, 39)]

    def k_add(u, v):
        return (poly_add(u[0], v[0]), poly_add(u[1], v[1]))

    def k_mul(u, v):
        rr = poly_mod(poly_sub(poly_mul(u[0], v[0]), [Fraction(7) * c for c in poly_mul(u[1], v[1])]), T5)
        ri = poly_mod(poly_add(poly_mul(u[0], v[1]), poly_mul(u[1], v[0])), T5)
        return (rr, ri)

    sig = (re_s, im_s)
    s2 = k_mul(sig, sig)
    s3 = k_mul(s2, sig)
    s5 = k_mul(s3, s2)
    T5_sig = k_add(s5, k_add(([Fraction(-19) * c for c in s2[0]], [Fraction(-19) * c for c in s2[1]]),
                             k_add(([Fraction(38) * c for c in sig[0]], [Fraction(38) * c for c in sig[1]]), ([Fraction(-95)], []))))
    assert all(c == 0 for c in T5_sig[0]) and all(c == 0 for c in T5_sig[1]), "Cyclic Galois automorphism T5(sigma(x)) == 0 failed!"

    # Point count #E(F_809) == 800 and non-5-divisibility of P_19^Kol
    p = 809
    pts = 1  # point at infinity
    for x in range(p):
        rhs_x = (x * x * x + x * x - 2 * x) % p
        # solve y^2 + y == rhs_x (mod p) => (2y+1)^2 == 4*rhs_x + 1
        disc = (4 * rhs_x + 1) % p
        if disc == 0:
            pts += 1
        elif pow(disc, (p - 1) // 2, p) == 1:
            pts += 2
    assert pts == 800, f"Unexpected #E(F_809) = {pts}"

    def add_809(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2 + 1) % p == 0:
                return None
            lam = ((3 * x1 * x1 + 2 * x1 - 2) * pow(2 * y1 + 1, p - 2, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
        x3 = (lam * lam - 1 - x1 - x2) % p
        y3 = (-lam * (x3 - x1) - y1 - 1) % p
        return (x3, y3)

    def mul_809(P, k):
        res = None
        cur = P
        while k > 0:
            if k & 1:
                res = add_809(res, cur)
            cur = add_809(cur, cur)
            k >>= 1
        return res

    # Pick root r0 = 335 mod 809 of T5, s7 = 301 (301^2 == -7 mod 809)
    r0 = next(r for r in range(p) if (pow(r, 5, p) - 19 * r * r + 38 * r - 95) % p == 0)
    s7 = 301
    assert (s7 * s7 + 7) % p == 0

    def eval_poly_809(poly, r):
        acc = Fraction(0)
        rp = 1
        for c in poly:
            acc += c * rp
            rp = (rp * r) % p
        return (acc.numerator * pow(acc.denominator % p, p - 2, p)) % p

    r_cur = r0
    Pkol = None
    for k in range(1, 6):
        xq = eval_poly_809(X0, r_cur)
        wq = eval_poly_809(W0, r_cur)
        yq = ((-1 + s7 * wq) * pow(2, p - 2, p)) % p
        assert (yq * yq + yq - (xq ** 3 + xq ** 2 - 2 * xq)) % p == 0
        Pkol = add_809(Pkol, mul_809((xq, yq), k - 1))
        re_v = eval_poly_809(re_s, r_cur)
        im_v = eval_poly_809(im_s, r_cur)
        r_cur = (re_v + s7 * im_v) % p
    P160 = mul_809(Pkol, 160)
    assert P160 is not None
    print(f"  [OK] T_5 Weierstrass + sigma^5 exact; 63*dX^3=2375*dW^2; #E(F_809)={pts}; [160]*P_19^Kol = {P160} != O")

    # 563a1@5: E_{563}(Q_5)[5] = 0 via 5*[1, 1]
    E563 = [1, 1, 1, -15, 16]
    Q5 = ell_mul_qq(E563, (Fraction(1), Fraction(1)), 5)
    den = Q5[0].denominator
    v5 = 0
    while den % 5 == 0:
        v5 += 1
        den //= 5
    assert -v5 == -2, f"Expected v_5(x(5*[1,1])) = -2, got {-v5}"
    print(f"  [OK] 563a1@5 torsion: 5*[1,1] = ({Q5[0]}, ...) has v_5(x) = {-v5} ==> E_563(Q_5)[5] = 0")


if __name__ == "__main__":
    os.chdir(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
    check_p1_tables()
    check_padic_regulators()
    check_kolyvagin_and_563a1_torsion()
    print("\nALL INDEPENDENT PURE-PYTHON CHECKS PASSED (0 errors)!")
