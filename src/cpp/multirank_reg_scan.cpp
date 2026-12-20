// Multi-Rank p-adic Schneider Regulator Degeneracy Scanner & Katz e_2 Engine
// Supports arbitrary Weierstrass models E: y^2 + a1 x y + a3 y = x^3 + a2 x^2 + a4 x + a6
// over Ranks r = 2, 3, 4, 5, arbitrary Tamagawa-scaled generators [L_tam] P_i = (u/d^2, v/d^3),
// O(p^{1/4}) BSGS point counting with multi-point uniqueness verification,
// O(log p) projective division-polynomial p-adic height matrix mod p,
// and O(p / 12) Katz-Serre-Ramanujan e_2(E, omega_E) mod p evaluation at degenerate primes.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using u64 = uint64_t;
using i64 = int64_t;
using u128 = unsigned __int128;
using i128 = __int128;

// Arbitrary-precision base-10^9 signed integer for zero-overflow generator coordinates & disc
struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    int sign = 1; // +1 or -1 (0 represented as sign=1, limbs={})
    std::vector<uint32_t> d;

    static BigInt from_str(const std::string& s) {
        BigInt res;
        size_t pos = 0;
        while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\t' || s[pos] == '\n' || s[pos] == '\r')) ++pos;
        if (pos < s.size() && (s[pos] == '-' || s[pos] == '+')) {
            if (s[pos] == '-') res.sign = -1;
            ++pos;
        }
        while (pos < s.size() && s[pos] == '0') ++pos;
        if (pos == s.size()) { res.sign = 1; return res; }
        for (size_t end = s.size(); end > pos; ) {
            size_t start = (end >= pos + 9) ? (end - 9) : pos;
            uint32_t limb = 0;
            for (size_t k = start; k < end; ++k) limb = limb * 10U + (uint32_t)(s[k] - '0');
            res.d.push_back(limb);
            end = start;
        }
        while (!res.d.empty() && res.d.back() == 0) res.d.pop_back();
        if (res.d.empty()) res.sign = 1;
        return res;
    }

    static BigInt from_i64(i64 x) {
        return from_str(std::to_string(x));
    }

    u64 mod_u64(u64 M) const {
        if (d.empty()) return 0;
        u64 r = 0;
        for (size_t i = d.size(); i-- > 0; ) {
            r = (u64)(((u128)r * BASE + d[i]) % M);
        }
        if (r == 0) return 0;
        return (sign < 0) ? (M - r) : r;
    }
};

static inline u64 add_mod(u64 a, u64 b, u64 M) {
    u64 s = a + b;
    return (s >= M || s < a) ? (s - M) : s;
}
static inline u64 sub_mod(u64 a, u64 b, u64 M) { return (a >= b) ? (a - b) : (a + M - b); }
static inline u64 mul_mod(u64 a, u64 b, u64 M) { return (u64)((u128)a * b % M); }
static inline u64 sqr_mod(u64 a, u64 M) { return mul_mod(a, a, M); }
static inline u64 cub_mod(u64 a, u64 M) { return mul_mod(sqr_mod(a, M), a, M); }
static inline u64 s_mod(i64 x, u64 M) {
    i128 r = (i128)x % (i128)M;
    if (r < 0) r += (i128)M;
    return (u64)r;
}
static u64 pow_mod(u64 base, u64 exp, u64 M) {
    u64 res = 1 % M;
    base %= M;
    while (exp > 0) {
        if (exp & 1ULL) res = mul_mod(res, base, M);
        base = mul_mod(base, base, M);
        exp >>= 1ULL;
    }
    return res;
}
static u64 inv_gcd(u64 a, u64 M, bool& ok) {
    a %= M;
    if (a == 0) { ok = false; return 0; }
    i128 t = 0, newt = 1;
    i128 r = (i128)M, newr = (i128)a;
    while (newr != 0) {
        i128 q = r / newr;
        i128 tt = t - q * newt; t = newt; newt = tt;
        i128 tr = r - q * newr; r = newr; newr = tr;
    }
    if (r != 1) { ok = false; return 0; }
    if (t < 0) t += (i128)M;
    ok = true;
    return (u64)t;
}
static inline u64 inv_prime(u64 a, u64 p) {
    return pow_mod(a, p - 2, p);
}

// Tonelli-Shanks sqrt mod prime p (p >= 3)
static bool sqrt_mod_prime(u64 n, u64 p, u64& root) {
    n %= p;
    if (n == 0) { root = 0; return true; }
    if (p % 4 == 3) {
        u64 r = pow_mod(n, (p + 1) / 4, p);
        if (sqr_mod(r, p) != n) return false;
        root = r;
        return true;
    }
    if (pow_mod(n, (p - 1) / 2, p) != 1) return false;
    u64 q = p - 1;
    uint32_t s = 0;
    while ((q & 1ULL) == 0) { q >>= 1; ++s; }
    u64 z = 2;
    while (pow_mod(z, (p - 1) / 2, p) != p - 1) ++z;
    uint32_t m = s;
    u64 c = pow_mod(z, q, p);
    u64 t = pow_mod(n, q, p);
    u64 R = pow_mod(n, (q + 1) / 2, p);
    while (t != 1) {
        uint32_t i = 1;
        u64 tt = sqr_mod(t, p);
        while (tt != 1) { tt = sqr_mod(tt, p); ++i; }
        u64 b = pow_mod(c, 1ULL << (m - i - 1), p);
        m = i;
        c = sqr_mod(b, p);
        t = mul_mod(t, c, p);
        R = mul_mod(R, b, p);
    }
    root = R;
    return true;
}

// Short Weierstrass affine / Jacobian EC ops over F_p (p >= 5): Y^2 = X^3 + A X + B
struct JPoint { u64 X, Y, Z; };
static inline JPoint j_dbl(const JPoint& P, u64 A, u64 p) {
    if (P.Z == 0 || P.Y == 0) return {1, 1, 0};
    u64 XX = sqr_mod(P.X, p);
    u64 YY = sqr_mod(P.Y, p);
    u64 YYYY = sqr_mod(YY, p);
    u64 ZZ = sqr_mod(P.Z, p);
    u64 S = mul_mod(4, mul_mod(P.X, YY, p), p);
    u64 M = add_mod(mul_mod(3, XX, p), mul_mod(A, sqr_mod(ZZ, p), p), p);
    u64 X3 = sub_mod(sqr_mod(M, p), mul_mod(2, S, p), p);
    u64 Y3 = sub_mod(mul_mod(M, sub_mod(S, X3, p), p), mul_mod(8, YYYY, p), p);
    u64 Z3 = mul_mod(2, mul_mod(P.Y, P.Z, p), p);
    return {X3, Y3, Z3};
}
static inline JPoint j_add(const JPoint& P, const JPoint& Q, u64 A, u64 p) {
    if (P.Z == 0) return Q;
    if (Q.Z == 0) return P;
    u64 Z1Z1 = sqr_mod(P.Z, p), Z2Z2 = sqr_mod(Q.Z, p);
    u64 U1 = mul_mod(P.X, Z2Z2, p), U2 = mul_mod(Q.X, Z1Z1, p);
    u64 S1 = mul_mod(P.Y, mul_mod(Q.Z, Z2Z2, p), p);
    u64 S2 = mul_mod(Q.Y, mul_mod(P.Z, Z1Z1, p), p);
    if (U1 == U2) {
        if (S1 == S2) return j_dbl(P, A, p);
        return {1, 1, 0};
    }
    u64 H = sub_mod(U2, U1, p);
    u64 I = sqr_mod(mul_mod(2, H, p), p);
    u64 J = mul_mod(H, I, p);
    u64 r = mul_mod(2, sub_mod(S2, S1, p), p);
    u64 V = mul_mod(U1, I, p);
    u64 X3 = sub_mod(sub_mod(sqr_mod(r, p), J, p), mul_mod(2, V, p), p);
    u64 Y3 = sub_mod(mul_mod(r, sub_mod(V, X3, p), p), mul_mod(2, mul_mod(S1, J, p), p), p);
    u64 Z3 = mul_mod(sub_mod(sub_mod(sqr_mod(add_mod(P.Z, Q.Z, p), p), Z1Z1, p), Z2Z2, p), H, p);
    return {X3, Y3, Z3};
}
static JPoint j_mul(JPoint P, u64 k, u64 A, u64 p) {
    JPoint R = {1, 1, 0};
    while (k > 0) {
        if (k & 1ULL) R = j_add(R, P, A, p);
        k >>= 1ULL;
        if (k > 0) P = j_dbl(P, A, p);
    }
    return R;
}

static void to_short_weierstrass_mod(i64 a1, i64 a2, i64 a3, i64 a4, i64 a6, u64 p,
                                     u64& b2p, u64& c4p, u64& c6p, u64& Asw, u64& Bsw) {
    u64 u1 = s_mod(a1, p), u2 = s_mod(a2, p), u3 = s_mod(a3, p), u4 = s_mod(a4, p), u6 = s_mod(a6, p);
    b2p = add_mod(sqr_mod(u1, p), mul_mod(4, u2, p), p);
    u64 b4p = add_mod(mul_mod(2, u4, p), mul_mod(u1, u3, p), p);
    u64 b6p = add_mod(sqr_mod(u3, p), mul_mod(4, u6, p), p);
    c4p = sub_mod(sqr_mod(b2p, p), mul_mod(24 % p, b4p, p), p);
    u64 b2cb = mul_mod(b2p, sqr_mod(b2p, p), p);
    c6p = add_mod(sub_mod(0, b2cb, p), sub_mod(mul_mod(36 % p, mul_mod(b2p, b4p, p), p), mul_mod(216 % p, b6p, p), p), p);
    Asw = sub_mod(0, mul_mod(27 % p, c4p, p), p);
    Bsw = sub_mod(0, mul_mod(54 % p, c6p, p), p);
}

// Compute exact #E(F_p) using Legendre count for p < 1500 and verified BSGS for p >= 1500
static u64 compute_card_Fp(i64 a1, i64 a2, i64 a3, i64 a4, i64 a6, u64 p) {
    u64 b2p, c4p, c6p, Asw, Bsw;
    to_short_weierstrass_mod(a1, a2, a3, a4, a6, p, b2p, c4p, c6p, Asw, Bsw);

    if (p < 1500ULL) {
        i64 ap = 0;
        u64 halfp = (p - 1) / 2;
        for (u64 x = 0; x < p; ++x) {
            u64 rhs = add_mod(add_mod(cub_mod(x, p), mul_mod(Asw, x, p), p), Bsw, p);
            if (rhs != 0) {
                u64 ls = pow_mod(rhs, halfp, p);
                ap += (ls == 1) ? -1 : 1;
            }
        }
        return (u64)((i64)p + 1 - ap);
    }

    u64 sq = (u64)std::ceil(2.0 * std::sqrt((double)p)) + 2ULL;
    u64 lo = (p + 1 > sq) ? (p + 1 - sq) : 1ULL;
    u64 hi = p + 1 + sq;
    u64 width = hi - lo + 1ULL;
    u64 B = (u64)std::ceil(std::sqrt((double)width)) + 1ULL;

    std::vector<u64> cands;
    bool cands_init = false;
    u64 n = 1;
    std::vector<JPoint> baby_J(B);
    std::vector<u64> baby_x(B);
    std::vector<std::pair<u64, u64>> giant_cand;

    for (u64 attempt = 0; attempt < 24; ++attempt) {
        u64 x = 0, y = 0;
        bool is_twist = false;
        while (true) {
            ++n;
            u64 rhs = add_mod(add_mod(cub_mod(n, p), mul_mod(Asw, n, p), p), Bsw, p);
            if (rhs == 0) { x = n; y = 0; is_twist = false; break; }
            u64 r;
            if (sqrt_mod_prime(rhs, p, r)) {
                x = n; y = r; is_twist = false; break;
            } else {
                x = mul_mod(n, rhs, p);
                y = sqr_mod(rhs, p);
                is_twist = true;
                break;
            }
        }
        u64 Acur = Asw, Bcur = Bsw;
        if (is_twist) {
            u64 rhs = add_mod(add_mod(cub_mod(n, p), mul_mod(Asw, n, p), p), Bsw, p);
            u64 dd = sqr_mod(rhs, p);
            Acur = mul_mod(Asw, dd, p);
            Bcur = mul_mod(Bsw, mul_mod(rhs, dd, p), p);
        }
        (void)Bcur;
        JPoint P = {x, y, 1};

        if (!cands_init) {
            baby_J[0] = {1, 1, 0};
            if (B > 1) baby_J[1] = P;
            u64 small_ord = 0;
            for (u64 j = 2; j < B; ++j) {
                baby_J[j] = j_add(baby_J[j - 1], P, Acur, p);
                if (baby_J[j].Z == 0 && small_ord == 0) {
                    small_ord = j;
                    break;
                }
            }
            if (small_ord > 0) {
                for (u64 m = ((lo + small_ord - 1) / small_ord) * small_ord; m <= hi; m += small_ord) {
                    cands.push_back(is_twist ? (2 * (p + 1) - m) : m);
                }
                std::sort(cands.begin(), cands.end());
                cands.erase(std::unique(cands.begin(), cands.end()), cands.end());
                cands_init = true;
                if (cands.size() == 1) return cands[0];
                continue;
            }
            std::vector<u64> z_pref(B, 1);
            for (u64 j = 1; j < B; ++j) z_pref[j] = mul_mod(z_pref[j - 1], sqr_mod(baby_J[j].Z, p), p);
            u64 cur_inv = inv_prime(z_pref[B - 1], p);
            for (u64 j = B - 1; j >= 1; --j) {
                u64 z2i = mul_mod(cur_inv, z_pref[j - 1], p);
                baby_x[j] = mul_mod(baby_J[j].X, z2i, p);
                cur_inv = mul_mod(cur_inv, sqr_mod(baby_J[j].Z, p), p);
            }
            // Giant step G = [B] P (if G.Z == 0, order divides B!)
            JPoint G = j_mul(P, B, Acur, p);
            u64 nG = (width + B - 1) / B + 1;
            std::vector<JPoint> giant_J(nG);
            giant_J[0] = j_mul(P, lo, Acur, p);
            for (u64 k = 1; k < nG; ++k) giant_J[k] = j_add(giant_J[k - 1], G, Acur, p);

            // Check any giant_J[k].Z == 0 directly
            std::vector<u64> g_pref(nG, 1), g_x(nG, 0);
            u64 accum = 1;
            for (u64 k = 0; k < nG; ++k) {
                if (giant_J[k].Z != 0) accum = mul_mod(accum, sqr_mod(giant_J[k].Z, p), p);
                g_pref[k] = accum;
            }
            u64 gi = inv_prime(accum, p);
            for (u64 k = nG; k-- > 0; ) {
                if (giant_J[k].Z == 0) {
                    u64 m = lo + k * B;
                    if (m >= lo && m <= hi) cands.push_back(is_twist ? (2 * (p + 1) - m) : m);
                } else {
                    u64 prev = (k == 0) ? 1 : g_pref[k - 1];
                    u64 z2i = mul_mod(gi, prev, p);
                    g_x[k] = mul_mod(giant_J[k].X, z2i, p);
                    gi = mul_mod(gi, sqr_mod(giant_J[k].Z, p), p);
                    for (u64 j = 1; j < B; ++j) {
                        if (baby_J[j].Z != 0 && baby_x[j] == g_x[k]) {
                            // Compare Y affine quickly: P = ±j*Q -> check (giant_J[k] ± baby_J[j]).Z == 0!
                            u64 mplus = lo + k * B + j;
                            u64 mminus = lo + k * B - j;
                            if (mplus >= lo && mplus <= hi) {
                                JPoint sum = j_add(giant_J[k], baby_J[j], Acur, p);
                                if (sum.Z == 0) {
                                    // lo + k*B == -j => lo + k*B + j == 0 mod ord(P)
                                    cands.push_back(is_twist ? (2 * (p + 1) - mplus) : mplus);
                                }
                            }
                            if (mminus >= lo && mminus <= hi) {
                                JPoint neg_bj = {baby_J[j].X, sub_mod(0, baby_J[j].Y, p), baby_J[j].Z};
                                JPoint sum = j_add(giant_J[k], neg_bj, Acur, p);
                                if (sum.Z == 0) {
                                    cands.push_back(is_twist ? (2 * (p + 1) - mminus) : mminus);
                                }
                            }
                        }
                    }
                }
            }
            std::sort(cands.begin(), cands.end());
            cands.erase(std::unique(cands.begin(), cands.end()), cands.end());
            cands_init = true;
        } else {
            std::vector<u64> next_cands;
            for (u64 mE : cands) {
                u64 m = is_twist ? (2 * (p + 1) - mE) : mE;
                if (j_mul(P, m, Acur, p).Z == 0) next_cands.push_back(mE);
            }
            cands.swap(next_cands);
        }
        if (cands.size() == 1) return cands[0];
    }
    if (!cands.empty()) return cands[0];
    std::fprintf(stderr, "FATAL: BSGS failed to find candidate for p=%llu\n", (unsigned long long)p);
    std::abort();
}

struct BigPt {
    BigInt u, v, d; // Q = [L_tam] P (u/d^2, v/d^3)
    BigInt u2, v2, d2; // Q2 = [2] Q (used when p | psi_2(Q))
};

struct CurveSpec {
    std::string label;
    int rank = 0;
    i64 a1 = 0, a2 = 0, a3 = 0, a4 = 0, a6 = 0;
    u64 L_tam = 1;
    u64 max_p = 100000;
    BigInt disc;
    std::vector<BigPt> pair_pts; // length r*(r+1)/2: i=0..r-1 diag, then i<j sums
};

// Computes h_p(Q) / p mod p using general Weierstrass division polynomials mod p^2 with m = Mp
// Note: Mp must satisfy p \nmid Mp and Mp * Q == O mod p.
static u64 hp_div_mp_mod_p(const CurveSpec& E, const BigPt& pt, u64 p, u64 Mp) {
    u64 M = p * p;
    u64 u0 = pt.u.mod_u64(M);
    u64 v0 = pt.v.mod_u64(M);
    u64 d0 = pt.d.mod_u64(M);
    u64 scale = mul_mod(E.L_tam % p, E.L_tam % p, p);

    u64 u_mod_p = u0 % p, v_mod_p = v0 % p, d_mod_p = d0 % p;
    (void)u_mod_p;
    u64 a1M = s_mod(E.a1, M), a2M = s_mod(E.a2, M), a3M = s_mod(E.a3, M), a4M = s_mod(E.a4, M), a6M = s_mod(E.a6, M);

    // Check 2-torsion mod p: 2*v + a1*u*d + a3*d^3 == 0 mod p -> use Q2 = [2] Q
    if (d_mod_p != 0) {
        u64 p2_num = add_mod(mul_mod(2, v_mod_p, p),
                     add_mod(mul_mod(s_mod(E.a1, p), mul_mod(u_mod_p, d_mod_p, p), p),
                             mul_mod(s_mod(E.a3, p), cub_mod(d_mod_p, p), p), p), p);
        if (p2_num == 0) {
            u0 = pt.u2.mod_u64(M);
            v0 = pt.v2.mod_u64(M);
            d0 = pt.d2.mod_u64(M);
            d_mod_p = d0 % p;
            scale = mul_mod(scale, 4 % p, p);
        }
    }

    if (d_mod_p == 0) {
        // Point Q already lies in E_1(Q_p): d = O(p), evaluate u = -(2v + a1 u d + a3 d^3) / (2 u) mod p^2
        u64 num = add_mod(mul_mod(2, v0, M), add_mod(mul_mod(a1M, mul_mod(u0, d0, M), M), mul_mod(a3M, cub_mod(d0, M), M), M), M);
        u64 neg_num = sub_mod(0, num, M);
        bool ok = false;
        u64 inv_2u = inv_gcd(mul_mod(2, u0, M), M, ok);
        if (!ok) {
            std::fprintf(stderr, "FATAL: inv_2u fail on %s p=%llu\n", E.label.c_str(), (unsigned long long)p);
            std::abort();
        }
        u64 uu = mul_mod(neg_num, inv_2u, M);
        u64 up1 = pow_mod(uu, p - 1, M);
        u64 lu = (sub_mod(1, up1, M) / p) % p;
        return mul_mod(mul_mod(2 % p, lu, p), inv_prime(scale, p), p);
    }

    bool ok_d = false;
    u64 d_inv = inv_gcd(d0, M, ok_d);
    u64 d2i = sqr_mod(d_inv, M), d3i = mul_mod(d2i, d_inv, M);
    u64 xx = mul_mod(u0, d2i, M);
    u64 yy = mul_mod(v0, d3i, M);

    u64 b2M = add_mod(sqr_mod(a1M, M), mul_mod(4, a2M, M), M);
    u64 b4M = add_mod(mul_mod(2, a4M, M), mul_mod(a1M, a3M, M), M);
    u64 b6M = add_mod(sqr_mod(a3M, M), mul_mod(4, a6M, M), M);
    u64 b8M = sub_mod(add_mod(add_mod(mul_mod(sqr_mod(a1M, M), a6M, M), mul_mod(4, mul_mod(a2M, a6M, M), M), M),
                              mul_mod(a2M, sqr_mod(a3M, M), M), M),
                      add_mod(mul_mod(a1M, mul_mod(a3M, a4M, M), M), sqr_mod(a4M, M), M), M);

    u64 x2 = sqr_mod(xx, M), x3 = mul_mod(x2, xx, M), x4 = sqr_mod(x2, M);
    u64 x5 = mul_mod(x4, xx, M), x6 = sqr_mod(x3, M);

    u64 p2 = add_mod(add_mod(mul_mod(2, yy, M), mul_mod(a1M, xx, M), M), a3M, M);
    bool ok_p2 = false;
    u64 ip2 = inv_gcd(p2, M, ok_p2);
    if (!ok_p2) {
        std::fprintf(stderr, "FATAL: inv_p2 fail on %s p=%llu\n", E.label.c_str(), (unsigned long long)p);
        std::abort();
    }
    u64 p3 = add_mod(add_mod(mul_mod(3, x4, M), mul_mod(b2M, x3, M), M),
                     add_mod(add_mod(mul_mod(3, mul_mod(b4M, x2, M), M), mul_mod(3, mul_mod(b6M, xx, M), M), M), b8M, M), M);
    u64 b2b8_b4b6 = sub_mod(mul_mod(b2M, b8M, M), mul_mod(b4M, b6M, M), M);
    u64 b4b8_b6sq = sub_mod(mul_mod(b4M, b8M, M), sqr_mod(b6M, M), M);
    u64 p4_in = add_mod(add_mod(mul_mod(2, x6, M), mul_mod(b2M, x5, M), M),
                add_mod(add_mod(mul_mod(5, mul_mod(b4M, x4, M), M), mul_mod(10, mul_mod(b6M, x3, M), M), M),
                add_mod(mul_mod(10, mul_mod(b8M, x2, M), M), add_mod(mul_mod(b2b8_b4b6, xx, M), b4b8_b6sq, M), M), M), M);
    u64 p4 = mul_mod(p2, p4_in, M);
    u64 p5 = sub_mod(mul_mod(p4, cub_mod(p2, M), M), cub_mod(p3, M), M);

    u64 w[8] = { sub_mod(0, p2, M), M - 1, 0, 1, p2, p3, p4, p5 };
    auto odd_at = [&](int off) -> u64 {
        return sub_mod(mul_mod(w[off + 2], cub_mod(w[off], M), M), mul_mod(w[off - 1], cub_mod(w[off + 1], M), M), M);
    };
    auto evn_at = [&](int off) -> u64 {
        u64 t1 = mul_mod(w[off + 2], sqr_mod(w[off - 1], M), M);
        u64 t2 = mul_mod(w[off - 2], sqr_mod(w[off + 1], M), M);
        return mul_mod(w[off], mul_mod(sub_mod(t1, t2, M), ip2, M), M);
    };

    int msb = 63 - __builtin_clzll(Mp);
    for (int bit = msb - 1; bit >= 0; --bit) {
        u64 nw[8];
        if (((Mp >> bit) & 1ULL) == 0) {
            nw[0] = odd_at(1); nw[1] = evn_at(2); nw[2] = odd_at(2); nw[3] = evn_at(3);
            nw[4] = odd_at(3); nw[5] = evn_at(4); nw[6] = odd_at(4); nw[7] = evn_at(5);
        } else {
            nw[0] = evn_at(2); nw[1] = odd_at(2); nw[2] = evn_at(3); nw[3] = odd_at(3);
            nw[4] = evn_at(4); nw[5] = odd_at(4); nw[6] = evn_at(5); nw[7] = odd_at(5);
        }
        for (int k = 0; k < 8; ++k) w[k] = nw[k];
    }

    const u64 pm2 = w[1], pm1 = w[2], pm = w[3], pp1 = w[4], pp2 = w[5];
    u64 phi_m = sub_mod(mul_mod(xx, sqr_mod(pm, M), M), mul_mod(pm1, pp1, M), M);
    u64 num_yt = sub_mod(mul_mod(pp2, sqr_mod(pm1, M), M), mul_mod(pm2, sqr_mod(pp1, M), M), M);
    bool ok_2p2 = false;
    u64 inv_2p2 = inv_gcd(mul_mod(2, p2, M), M, ok_2p2);
    u64 yt_pm3 = mul_mod(num_yt, inv_2p2, M);
    bool ok_phi = false;
    u64 inv_phi = inv_gcd(phi_m, M, ok_phi);
    if (!ok_phi || !ok_2p2) return 0; // higher multiplicity at p
    u64 d_exp = pow_mod(d0, (u128)Mp * Mp % (p * (p - 1)), M);
    u64 u = mul_mod(mul_mod(yt_pm3, inv_phi, M), d_exp, M);
    u64 lu = (sub_mod(1, pow_mod(u, p - 1, M), M) / p) % p;
    u64 denom_p = mul_mod(scale, sqr_mod(Mp % p, p), p);
    return mul_mod(mul_mod(2 % p, lu, p), inv_prime(denom_p, p), p);
}

// Universal O(p / 12) Katz-Serre-Ramanujan e_2(E, omega_E) mod p
static u64 compute_katz_e2_mod_p(i64 a1, i64 a2, i64 a3, i64 a4, i64 a6, u64 p) {
    u64 b2p, c4p, c6p, Asw, Bsw;
    to_short_weierstrass_mod(a1, a2, a3, a4, a6, p, b2p, c4p, c6p, Asw, Bsw);
    (void)Asw; (void)Bsw;
    u64 A = mul_mod(sub_mod(0, c4p, p), inv_prime(48 % p, p), p);
    u64 B = mul_mod(sub_mod(0, c6p, p), inv_prime(864 % p, p), p);

    u64 m = (p - 1) / 2;
    u64 r1 = (2 * m) / 3;
    u64 s1 = 2 * m - 3 * r1;
    u64 t1 = 2 * r1 - m;

    u64 num = 1, den = 1;
    for (u64 k = r1 + 1; k <= m; ++k) num = mul_mod(num, k, p);
    for (u64 k = 2; k <= s1; ++k) den = mul_mod(den, k, p);
    for (u64 k = 2; k <= t1; ++k) den = mul_mod(den, k, p);
    u64 coeff = mul_mod(num, inv_prime(den, p), p);

    u64 Ap = 0, dAp1 = 0, dAp2 = 0;
    if (A == 0 || B == 0) {
        u64 r = r1, s = s1, t = t1;
        while (true) {
            u64 As = pow_mod(A, s, p), Bt = pow_mod(B, t, p);
            Ap = add_mod(Ap, mul_mod(coeff, mul_mod(As, Bt, p), p), p);
            if (s > 0) dAp1 = add_mod(dAp1, mul_mod(coeff, mul_mod(s % p, mul_mod(pow_mod(A, s - 1, p), Bt, p), p), p), p);
            if (t > 0) dAp2 = add_mod(dAp2, mul_mod(coeff, mul_mod(As, mul_mod(t % p, pow_mod(B, t - 1, p), p), p), p), p);
            if (t < 2) break;
            u64 cn = mul_mod(r, mul_mod(t, t - 1, p), p);
            u64 cd = mul_mod(s + 1, mul_mod(s + 2, s + 3, p), p);
            coeff = mul_mod(coeff, mul_mod(cn, inv_prime(cd, p), p), p);
            --r; s += 3; t -= 2;
        }
    } else {
        const u64 A_inv = inv_prime(A, p), B_inv = inv_prime(B, p);
        const u64 A3 = cub_mod(A, p), B2inv = sqr_mod(B_inv, p);
        u64 As = pow_mod(A, s1, p), Bt = pow_mod(B, t1, p);
        u64 sum_s = 0, sum_t = 0;
        constexpr size_t BLK = 4096;
        std::vector<u64> dens(BLK), prefs(BLK), invs(BLK);
        u64 r = r1, s = s1, t = t1, total_steps = t1 / 2, done = 0;
        while (true) {
            u64 term = mul_mod(coeff, mul_mod(As, Bt, p), p);
            Ap = add_mod(Ap, term, p);
            if (s > 0) sum_s = add_mod(sum_s, mul_mod(term, s, p), p);
            if (t > 0) sum_t = add_mod(sum_t, mul_mod(term, t, p), p);
            if (done >= total_steps) break;
            size_t chunk = (total_steps - done > BLK) ? BLK : (size_t)(total_steps - done);
            u64 ss = s;
            for (size_t i = 0; i < chunk; ++i) {
                u64 d = mul_mod(ss + 1, mul_mod(ss + 2, ss + 3, p), p);
                dens[i] = d;
                prefs[i] = (i == 0) ? d : mul_mod(prefs[i - 1], d, p);
                ss += 3;
            }
            u64 cinv = inv_prime(prefs[chunk - 1], p);
            for (size_t i = chunk; i-- > 0; ) {
                invs[i] = (i == 0) ? cinv : mul_mod(cinv, prefs[i - 1], p);
                cinv = mul_mod(cinv, dens[i], p);
            }
            for (size_t i = 0; i < chunk; ++i) {
                u64 cn = mul_mod(r, mul_mod(t, t - 1, p), p);
                coeff = mul_mod(coeff, mul_mod(cn, invs[i], p), p);
                --r; s += 3; t -= 2;
                As = mul_mod(As, A3, p);
                Bt = mul_mod(Bt, B2inv, p);
                if (i + 1 < chunk) {
                    u64 tm = mul_mod(coeff, mul_mod(As, Bt, p), p);
                    Ap = add_mod(Ap, tm, p);
                    sum_s = add_mod(sum_s, mul_mod(tm, s, p), p);
                    if (t > 0) sum_t = add_mod(sum_t, mul_mod(tm, t, p), p);
                }
            }
            done += chunk;
        }
        dAp1 = mul_mod(sum_s, A_inv, p);
        dAp2 = mul_mod(sum_t, B_inv, p);
    }
    u64 dA = mul_mod(72 % p, B, p);
    u64 dB = sub_mod(0, mul_mod(16 % p, sqr_mod(A, p), p), p);
    u64 dAp = add_mod(mul_mod(dAp1, dA, p), mul_mod(dAp2, dB, p), p);
    return sub_mod(b2p, mul_mod(dAp, inv_prime(Ap, p), p), p);
}

static u64 det_mod_p(std::vector<u64> mat, int r, u64 p) {
    u64 det = 1;
    for (int i = 0; i < r; ++i) {
        int piv = -1;
        for (int k = i; k < r; ++k) if (mat[k * r + i] != 0) { piv = k; break; }
        if (piv < 0) return 0;
        if (piv != i) {
            for (int j = i; j < r; ++j) std::swap(mat[i * r + j], mat[piv * r + j]);
            det = (det == 0) ? 0 : (p - det);
        }
        u64 pval = mat[i * r + i];
        det = mul_mod(det, pval, p);
        u64 invp = inv_prime(pval, p);
        for (int k = i + 1; k < r; ++k) {
            u64 f = mul_mod(mat[k * r + i], invp, p);
            if (f == 0) continue;
            for (int j = i; j < r; ++j) {
                mat[k * r + j] = sub_mod(mat[k * r + j], mul_mod(f, mat[i * r + j], p), p);
            }
        }
    }
    return det;
}

static std::vector<uint32_t> sieve_primes(u64 limit) {
    std::vector<uint8_t> is_comp(limit + 1, 0);
    std::vector<uint32_t> primes;
    for (u64 i = 2; i * i <= limit; ++i) {
        if (!is_comp[i]) {
            for (u64 j = i * i; j <= limit; j += i) is_comp[j] = 1;
        }
    }
    for (u64 i = 5; i <= limit; ++i) if (!is_comp[i]) primes.push_back((uint32_t)i);
    return primes;
}

static void scan_curve(const CurveSpec& E, const std::vector<uint32_t>& all_primes, unsigned nthreads) {
    auto t0 = std::chrono::steady_clock::now();
    std::vector<uint32_t> primes;
    for (uint32_t p : all_primes) {
        if (p > E.max_p) break;
        primes.push_back(p);
    }
    std::atomic<size_t> cur_idx{0};
    std::atomic<u64> cnt_ord{0}, cnt_ss{0}, cnt_anom{0};
    struct DegHit { uint32_t p; i64 ap; u64 e2; std::string kind; };
    std::vector<DegHit> deg_hits;
    std::mutex mtx;

    unsigned nth = std::max(1u, nthreads);
    std::vector<std::thread> pool;
    for (unsigned t = 0; t < nth; ++t) {
        pool.emplace_back([&]() {
            int r = E.rank;
            std::vector<u64> H(r * r, 0), vals(r * (r + 1) / 2, 0);
            while (true) {
                size_t s = cur_idx.fetch_add(128, std::memory_order_relaxed);
                if (s >= primes.size()) break;
                size_t e = std::min(primes.size(), s + 128);
                u64 l_ord = 0, l_ss = 0, l_anom = 0;
                for (size_t idx = s; idx < e; ++idx) {
                    u64 p = primes[idx];
                    if (E.disc.mod_u64(p) == 0) continue;
                    if (E.L_tam % p == 0) continue;
                    u64 Mp = compute_card_Fp(E.a1, E.a2, E.a3, E.a4, E.a6, p);
                    i64 ap = (i64)p + 1 - (i64)Mp;
                    if (ap == 0 || (ap % (i64)p) == 0) {
                        ++l_ss;
                        continue;
                    }
                    if (Mp % p == 0) {
                        ++l_anom;
                        u64 e2 = (p >= 5) ? compute_katz_e2_mod_p(E.a1, E.a2, E.a3, E.a4, E.a6, p) : 0;
                        std::lock_guard<std::mutex> lk(mtx);
                        deg_hits.push_back({(uint32_t)p, ap, e2, "ANOMALOUS"});
                        continue;
                    }
                    ++l_ord;
                    for (size_t k = 0; k < vals.size(); ++k) {
                        vals[k] = hp_div_mp_mod_p(E, E.pair_pts[k], p, Mp);
                    }
                    for (int i = 0; i < r; ++i) H[i * r + i] = vals[i];
                    int kpos = r;
                    u64 inv2 = (p + 1) / 2;
                    for (int i = 0; i < r; ++i) {
                        for (int j = i + 1; j < r; ++j) {
                            u64 diff = sub_mod(vals[kpos++], add_mod(H[i * r + i], H[j * r + j], p), p);
                            u64 hij = mul_mod(diff, inv2, p);
                            H[i * r + j] = hij;
                            H[j * r + i] = hij;
                        }
                    }
                    if (det_mod_p(H, r, p) == 0) {
                        u64 e2 = compute_katz_e2_mod_p(E.a1, E.a2, E.a3, E.a4, E.a6, p);
                        std::lock_guard<std::mutex> lk(mtx);
                        deg_hits.push_back({(uint32_t)p, ap, e2, "DEGEN_ORD"});
                    }
                }
                cnt_ord.fetch_add(l_ord, std::memory_order_relaxed);
                cnt_ss.fetch_add(l_ss, std::memory_order_relaxed);
                cnt_anom.fetch_add(l_anom, std::memory_order_relaxed);
            }
        });
    }
    for (auto& th : pool) th.join();
    std::sort(deg_hits.begin(), deg_hits.end(), [](const DegHit& a, const DegHit& b) { return a.p < b.p; });
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("CURVE %-10s r=%d P<=%7llu | ord=%6llu ss=%4llu anom=%3llu | hits=%zu (%.2f s)\n",
                E.label.c_str(), E.rank, (unsigned long long)E.max_p,
                (unsigned long long)cnt_ord.load(), (unsigned long long)cnt_ss.load(),
                (unsigned long long)cnt_anom.load(), deg_hits.size(), dt);
    for (const auto& h : deg_hits) {
        std::printf("  HIT %-10s p=%7u ap=%6lld e2_mod_p=%7llu kind=%s\n",
                    E.label.c_str(), h.p, (long long)h.ap, (unsigned long long)h.e2, h.kind.c_str());
    }
    std::fflush(stdout);
}

static bool selftest() {
    // 5077a1 (r=3): p=7 (det=1), p=11 (det=6), p=661 (DEGEN, det=0, ap=10, e2=251)
    CurveSpec E3;
    E3.label = "5077a1"; E3.rank = 3; E3.a1 = 0; E3.a2 = 0; E3.a3 = 1; E3.a4 = -7; E3.a6 = 6;
    E3.L_tam = 1; E3.max_p = 700; E3.disc = BigInt::from_i64(5077);
    auto mk = [](i64 u, i64 v, i64 d, i64 u2, i64 v2, i64 d2) {
        return BigPt{BigInt::from_i64(u), BigInt::from_i64(v), BigInt::from_i64(d),
                     BigInt::from_i64(u2), BigInt::from_i64(v2), BigInt::from_i64(d2)};
    };
    // P1=(1,0), P2=(2,0), P3=(0,2), P1+P2=(-3,-1), P1+P3=(10,30), P2+P3=(1,0)? Wait [2,0]+[0,2] = (-2, 4)? Check in GP: (0-2)/(-2) = -1, x3 = 1-2-0 = -1? Wait!
    // Line through (2,0) and (0,2): y = -x + 2. Curve: (-x+2)^2 + (-x+2) = x^3 - 7x + 6 -> x^2-5x+6 = x^3-7x+6 -> x^3 - x^2 - 2x = x(x-2)(x+1) => x3 = -1 => y3 = 3 => negate (-1, -4)!
    // Line through (1,0) and (0,2): y = -2x + 2. (4x^2-8x+4)+(-2x+2) = 4x^2-10x+6 = x^3-7x+6 -> x^3 - 4x^2 + 3x = x(x-1)(x-3) => x3 = 3 => y3 = -4 => negate (3, 3)! Wait: 3^2 + 3 = 12, 27 - 21 + 6 = 12 -> YES [3, 3]!
    // Check 2*[1,0] = [1,-1]? Wait y^2+y = x^3-7x+6: tangent at (1,0): (2*0+1)y' = 3-7 = -4 => lambda = -4, y = -4(x-1). x3 = 16 - 2 = 14? Wait: (-4(x-1))^2 - 4(x-1) = 16(x-1)^2 - 4(x-1) = x^3-7x+6 -> sum roots = 16 -> x3 = 16 - 1 - 1 = 14? Wait: check x=14: 14^3 - 98 + 6 = 2652; 51^2+51 = 2652 => [14, 51] or [14, -52]! Check lambda=-4 => y3 = -4(14-1) = -52 => negate (14, 51)!
    // Check 2*[2,0]: 3*4-7=5 => x3 = 25-4 = 21, y3=5(19)=95 => negate [21,-96].
    // Check 2*[0,2]: 2*2+1=5, 3*0-7=-7 => lambda = -7/5 => x3 = 49/25, d=5! So in Q=(u/d^2, v/d^3), d=5 -> (49, -110, 5)? Not needed at p=7,11,661 (5*2+1? Only needed at p=5 where [2][0,2] has d%5==0!)
    E3.pair_pts = {
        mk(1, 0, 1, 14, 51, 1),
        mk(2, 0, 1, 21, -96, 1),
        mk(0, 2, 1, 49, -110, 5), // u2=49? Wait check 2*[0,2]: x=49/25 => wait at p=5 only sign %25 matters: check exact: (-7/5)^2 + (-7/5)*0 = 49/25, y = -((-7/5)(49/25) + 2) - 1 = -( -343/125 + 250/125 ) - 1 = -(-93/125) - 1 = -32/125 -> (49, -32, 5)! Wait let's fix v2=-32 in fact! (49*49...? Test! (49/25)^3 - 7(49/25) + 6 = (117649 - 214375 + 93750)/15625 = -2976/15625 = (-32/125)^2 + (-32/125)? (1024 - 4000)/15625 = -2976/15625 -> YES!! exact!)
        mk(-3, -1, 1, 0, 0, 1), // -3,-1: 2(-1)+1=-1 (never 0 mod p!)
        mk(3, 3, 1, 0, 0, 1),   // 3,3: 2*3+1=7! Add 2*[3,3]: lambda=(27-7)/7=20/7 => d=7! x3 = 400/49 - 6 = 106/49 => y3 = -(20/7)*(106/49 - 3) - 3 - 1 = -(20/7)*(-41/49) - 4 = (820 - 1372)/343 = -552/343 -> (106, -552, 7)!
        mk(-1, -4, 1, 0, 0, 1) // -1,-4: 2(-4)+1=-7! At p=7 it's 2-torsion -> d=7 -> (-1, -4) -> 2*(-1,-4): lambda=(3-7)/(-7)=4/7 => x3=16/49+2 = 114/49 => y3=-(4/7)(114/49+1) - (-4) - 1 = -(4/7)(163/49) + 3 = (-652 + 1029)/343 = 377/343!
    };
    E3.pair_pts[4] = mk(3, 3, 1, 106, -552, 7);
    E3.pair_pts[5] = mk(-1, -4, 1, 114, 377, 7);

    auto test_one = [&](u64 p, u64 exp_det, u64 exp_e2) -> bool {
        u64 Mp = compute_card_Fp(E3.a1, E3.a2, E3.a3, E3.a4, E3.a6, p);
        std::vector<u64> vals(6), H(9);
        for (int k = 0; k < 6; ++k) vals[k] = hp_div_mp_mod_p(E3, E3.pair_pts[k], p, Mp);
        H[0] = vals[0]; H[4] = vals[1]; H[8] = vals[2];
        u64 inv2 = (p + 1) / 2;
        H[1] = H[3] = mul_mod(sub_mod(vals[3], add_mod(H[0], H[4], p), p), inv2, p);
        H[2] = H[6] = mul_mod(sub_mod(vals[4], add_mod(H[0], H[8], p), p), inv2, p);
        H[5] = H[7] = mul_mod(sub_mod(vals[5], add_mod(H[4], H[8], p), p), inv2, p);
        u64 det = det_mod_p(H, 3, p);
        u64 e2 = compute_katz_e2_mod_p(E3.a1, E3.a2, E3.a3, E3.a4, E3.a6, p);
        std::printf("[selftest] 5077a1@%llu: Mp=%llu det=%llu (exp=%llu) e2=%llu (exp=%llu)\n",
                    (unsigned long long)p, (unsigned long long)Mp,
                    (unsigned long long)det, (unsigned long long)exp_det,
                    (unsigned long long)e2, (unsigned long long)exp_e2);
        return det == exp_det && (exp_e2 == 0 || e2 == exp_e2);
    };
    bool ok = test_one(7, 1, 0) && test_one(11, 6, 0) && test_one(661, 0, 251);
    return ok;
}

int main(int argc, char** argv) {
    unsigned nth = std::max(1u, std::thread::hardware_concurrency());
    if (argc >= 2 && std::strcmp(argv[1], "--selftest") == 0) {
        if (!selftest()) return 1;
        std::printf("multirank_reg_scan --selftest PASSED!\n");
        return 0;
    }
    if (argc >= 2 && std::strcmp(argv[1], "--stdin") == 0) {
        std::vector<CurveSpec> specs;
        std::string line;
        u64 global_max_p = 100;
        while (std::getline(std::cin, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream iss(line);
            CurveSpec sp;
            std::string disc_s;
            if (!(iss >> sp.label >> sp.rank >> sp.a1 >> sp.a2 >> sp.a3 >> sp.a4 >> sp.a6 >> sp.L_tam >> sp.max_p >> disc_s)) {
                continue;
            }
            sp.disc = BigInt::from_str(disc_s);
            global_max_p = std::max(global_max_p, sp.max_p);
            int m = sp.rank * (sp.rank + 1) / 2;
            sp.pair_pts.reserve(m);
            for (int k = 0; k < m; ++k) {
                if (!std::getline(std::cin, line)) break;
                std::istringstream pss(line);
                std::string u1, v1, d1, u2, v2, d2;
                pss >> u1 >> v1 >> d1 >> u2 >> v2 >> d2;
                sp.pair_pts.push_back({BigInt::from_str(u1), BigInt::from_str(v1), BigInt::from_str(d1),
                                       BigInt::from_str(u2), BigInt::from_str(v2), BigInt::from_str(d2)});
            }
            specs.push_back(std::move(sp));
        }
        auto primes = sieve_primes(global_max_p);
        for (const auto& sp : specs) scan_curve(sp, primes, nth);
        return 0;
    }
    std::fprintf(stderr, "Usage: %s --selftest | --stdin\n", argv[0]);
    return 1;
}
