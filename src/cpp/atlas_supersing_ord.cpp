// =============================================================================
// atlas_supersing_ord.cpp
// =============================================================================
// Phase VII (v6.0.0) Track 2 Part B:
// Multi-curve AVX2 + FMA p-adic BSD & Pollack L_p^+ / Schneider Reg_p solver
// across ALL 8 non-CM prime-conductor rank-2 curves N < 1,000:
//   389a1, 433a1, 563a1, 571b1, 643a1, 709a1, 997b1, 997c1
//
// Features:
//   1. Exact BigInt/64-bit Weierstrass group order O(p^{1/4}) BSGS #E(F_p),
//      exact O(log p) general-Weierstrass division-polynomial p-adic height
//      ladder (m = p + 1 - a_p) computing Reg_p / p^2 mod p (ordinary) and
//      D_cris component-1 regulator det1 mod p (supersingular, m = p + 1),
//      gracefully flagging det1 == 0 mod p (e.g., 709a1@61) without /0.
//   2. Shared 16-lane AVX2 + FMA Euclidean CF stream with L2/L3 folded
//      Heilbronn/Manin tables and _mm256_i32gather_epi32 (zero stack spill!).
//   3. --ordinary-10k: all primes 5 <= p < 10,000 shared across all 7 conductors
//      (8 curves in one Euclidean stream), checking both good ordinary and
//      supersingular primes and reporting any anomalous (a_p = 1) or
//      degenerate (Reg_p / p^2 = 0 mod p) occurrences.
//   4. --supersing-100k: all supersingular primes (a_p = 0) < 100,000 across
//      all 8 prime-conductor curves (with --skip-389a1 option), resumable via
//      atomic file logging + --max-secs budget.
// =============================================================================

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#if defined(__AVX2__) && defined(__FMA__)
#include <immintrin.h>
#endif
#include <map>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

using u64  = uint64_t;
using i64  = int64_t;
using u128 = unsigned __int128;

// -----------------------------------------------------------------------------
// Modular arithmetic helpers
// -----------------------------------------------------------------------------
static inline u64 add_mod(u64 a, u64 b, u64 M) {
    u64 s = a + b;
    return (s >= M) ? (s - M) : s;
}
static inline u64 sub_mod(u64 a, u64 b, u64 M) {
    return (a >= b) ? (a - b) : (a + M - b);
}
static inline u64 mul_mod(u64 a, u64 b, u64 M) {
    return (u64)((u128)a * b % M);
}
static inline u64 sqr_mod(u64 a, u64 M) { return mul_mod(a, a, M); }
static inline u64 cub_mod(u64 a, u64 M) { return mul_mod(sqr_mod(a, M), a, M); }
static inline u64 s_mod(i64 x, u64 M) {
    i64 r = x % (i64)M;
    return (u64)(r < 0 ? r + (i64)M : r);
}
static u64 pow_mod(u64 base, u64 exp, u64 M) {
    u64 res = 1 % M;
    base %= M;
    while (exp > 0) {
        if (exp & 1ULL) res = mul_mod(res, base, M);
        base = mul_mod(base, base, M);
        exp >>= 1;
    }
    return res;
}
static u64 inv_gcd(u64 a, u64 M, bool& ok) {
    i64 t = 0, newt = 1;
    i64 r = (i64)M, newr = (i64)(a % M);
    while (newr != 0) {
        i64 q = r / newr;
        i64 tmp_t = t - q * newt; t = newt; newt = tmp_t;
        i64 tmp_r = r - q * newr; r = newr; newr = tmp_r;
    }
    if (r != 1) { ok = false; return 0; }
    ok = true;
    return (t < 0) ? (u64)(t + (i64)M) : (u64)t;
}
static inline u64 inv_prime(u64 a, u64 p) {
    return pow_mod(a, p - 2, p);
}

// -----------------------------------------------------------------------------
// Curve Definitions & Manin P^1(F_N) Tables
// -----------------------------------------------------------------------------
struct PtUVD {
    i64 u, v, d;
    i64 u2, v2, d2;
};

struct CurveCfg {
    const char* label;
    uint32_t N;
    i64 a1, a2, a3, a4, a6, disc;
    PtUVD pts[3]; // P1, P2, P1+P2
    const char* p1_path;
};

static const CurveCfg CURVES[8] = {
    {"389a1", 389, 0,  1, 1,  -2,  0,  389, {{0,0,1, 3,5,1},     {1,0,1, 6,-16,1},      {-2,-1,1, 39,246,1}},      "data/p1_389a1.txt"},
    {"433a1", 433, 1,  0, 0,   0,  1, -433, {{0,1,1, -1,-7,2},   {-1,1,1, 8,-27,1},     {1,-2,1, -8,-7,3}},       "data/p1_433a1.txt"},
    {"563a1", 563, 1,  1, 1, -15, 16, -563, {{2,-2,1, 1,-3,1},   {4,4,1, 329,-2423,13},  {5,-13,1, 829,-17773,20}},"data/p1_563a1.txt"},
    {"571b1", 571, 0,  1, 1,  -4,  2, -571, {{1,0,1, -2,2,1},    {0,1,1, 7,-26,3},      {-1,-3,1, 34,73,5}},      "data/p1_571b1.txt"},
    {"643a1", 643, 1,  0, 0,  -4,  3, -643, {{1,0,1, -2,-1,1},   {2,1,1, 13,17,4},      {-1,3,1, 46,-321,5}},     "data/p1_643a1.txt"},
    {"709a1", 709, 0, -1, 1,  -2,  0,  709, {{0,0,1, 5,9,1},     {-1,0,1, 12,-40,1},    {2,-1,1, 33,186,1}},      "data/p1_709a1.txt"},
    {"997b1", 997, 0, -1, 1,  -5, -3,  997, {{-1,0,1, 3,-1,1},   {-3,-3,2, 881,25857,4},{5,8,1, 999,-17457,17}}, "data/p1_997b1.txt"},
    {"997c1", 997, 0, -1, 1, -24, 54,  997, {{3,0,1, 4,2,1},     {1,5,1, 408,-1385,11}, {13,-3,2, 273,-4239,4}},  "data/p1_997c1.txt"}
};

static constexpr int NUM_CURVES = 8;
static constexpr int NUM_CONDS  = 7; // 389, 433, 563, 571, 643, 709, 997
static const uint32_t CONDS[NUM_CONDS] = {389, 433, 563, 571, 643, 709, 997};
static constexpr uint32_t MAX_HALF_STRIDE = 499; // (997 + 1) / 2

// Flat L2/L3-friendly folded tables:
// For single-curve lookups (e.g. --supersing-100k): int8_t T_single[8][half*half + 8]
// For shared 997b1/997c1 gather: uint16_t T_pair997[499*499 + 8] (byte0=997b1, byte1=997c1)
struct CurveTables {
    std::vector<int8_t> p1[NUM_CURVES];
    std::vector<int8_t> T_single[NUM_CURVES];
    std::vector<uint16_t> T_pair997;
    uint32_t half[NUM_CURVES];
    double cN[NUM_CONDS];
    double invN[NUM_CONDS];
    double hstride[NUM_CONDS];

    void init() {
        for (int ci = 0; ci < NUM_CURVES; ++ci) {
            std::ifstream in(CURVES[ci].p1_path);
            if (!in) {
                std::fprintf(stderr, "FATAL: cannot open %s\n", CURVES[ci].p1_path);
                std::exit(1);
            }
            uint32_t N_file = 0;
            in >> N_file;
            if (N_file != CURVES[ci].N) {
                std::fprintf(stderr, "FATAL: N mismatch in %s (%u vs %u)\n",
                             CURVES[ci].p1_path, N_file, CURVES[ci].N);
                std::exit(1);
            }
            p1[ci].resize(N_file);
            for (uint32_t i = 0; i < N_file; ++i) {
                int v = 0;
                in >> v;
                p1[ci][i] = (int8_t)v;
            }
            uint32_t N = N_file;
            uint32_t h = (N + 1) / 2;
            half[ci] = h;
            T_single[ci].assign((size_t)h * h + 16, 0);
            for (uint32_t u = 1; u < h; ++u) {
                uint32_t cinv = (uint32_t)inv_prime(u, N);
                for (uint32_t v = 0; v < h; ++v) {
                    T_single[ci][(size_t)u * h + v] = p1[ci][(v * cinv) % N];
                }
            }
        }
        T_pair997.assign((size_t)499 * 499 + 16, 0);
        for (size_t idx = 0; idx < (size_t)499 * 499; ++idx) {
            uint8_t b = (uint8_t)T_single[6][idx];
            uint8_t c = (uint8_t)T_single[7][idx];
            T_pair997[idx] = (uint16_t)b | ((uint16_t)c << 8);
        }
        for (int k = 0; k < NUM_CONDS; ++k) {
            cN[k] = (double)CONDS[k];
            invN[k] = 1.0 / (double)CONDS[k];
            hstride[k] = (double)((CONDS[k] + 1) / 2);
        }
    }
};

// -----------------------------------------------------------------------------
// O(p^{1/4}) BSGS #E(F_p) (handles general Weierstrass a1..a6)
// -----------------------------------------------------------------------------
static inline u64 mod_sqrt_p(u64 a, u64 p) {
    a %= p;
    if (a == 0) return 0;
    if (p % 4 == 3) return pow_mod(a, (p + 1) / 4, p);
    u64 q = p - 1, s = 0;
    while ((q & 1ULL) == 0) { q >>= 1; ++s; }
    u64 z = 2;
    while (pow_mod(z, (p - 1) / 2, p) != p - 1) ++z;
    u64 m = s, c = pow_mod(z, q, p), t = pow_mod(a, q, p), r = pow_mod(a, (q + 1) / 2, p);
    while (t != 1) {
        u64 i = 1, tt = sqr_mod(t, p);
        while (tt != 1) { tt = sqr_mod(tt, p); ++i; }
        u64 b = c;
        for (u64 k = 0; k < m - i - 1; ++k) b = sqr_mod(b, p);
        m = i;
        c = sqr_mod(b, p);
        t = mul_mod(t, c, p);
        r = mul_mod(r, b, p);
    }
    return r;
}

static inline int legendre_sym(u64 a, u64 p) {
    a %= p;
    if (a == 0) return 0;
    u64 l = pow_mod(a, (p - 1) / 2, p);
    return (l == 1) ? 1 : -1;
}

struct JacPt { u64 X, Y, Z; bool inf; };

static inline JacPt ec_dbl(const JacPt& P, u64 A, u64 p) {
    if (P.inf || P.Y == 0) return {0, 1, 0, true};
    u64 X1 = P.X, Y1 = P.Y, Z1 = P.Z;
    u64 XX = sqr_mod(X1, p), YY = sqr_mod(Y1, p), YYYY = sqr_mod(YY, p), ZZ = sqr_mod(Z1, p);
    u64 S = mul_mod(2, sub_mod(sqr_mod(add_mod(X1, YY, p), p), add_mod(XX, YYYY, p), p), p);
    u64 M = add_mod(mul_mod(3, XX, p), mul_mod(A, sqr_mod(ZZ, p), p), p);
    u64 X3 = sub_mod(sqr_mod(M, p), mul_mod(2, S, p), p);
    u64 Y3 = sub_mod(mul_mod(M, sub_mod(S, X3, p), p), mul_mod(8, YYYY, p), p);
    u64 Z3 = sub_mod(sqr_mod(add_mod(Y1, Z1, p), p), add_mod(YY, ZZ, p), p);
    return {X3, Y3, Z3, false};
}

static inline JacPt ec_add(const JacPt& P, const JacPt& Q, u64 A, u64 p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    u64 Z1Z1 = sqr_mod(P.Z, p), Z2Z2 = sqr_mod(Q.Z, p);
    u64 U1 = mul_mod(P.X, Z2Z2, p), U2 = mul_mod(Q.X, Z1Z1, p);
    u64 S1 = mul_mod(P.Y, mul_mod(Q.Z, Z2Z2, p), p);
    u64 S2 = mul_mod(Q.Y, mul_mod(P.Z, Z1Z1, p), p);
    if (U1 == U2) {
        if (S1 == S2) return ec_dbl(P, A, p);
        return {0, 1, 0, true};
    }
    u64 H = sub_mod(U2, U1, p);
    u64 I = sqr_mod(add_mod(H, H, p), p);
    u64 J = mul_mod(H, I, p);
    u64 r = mul_mod(2, sub_mod(S2, S1, p), p);
    u64 V = mul_mod(U1, I, p);
    u64 X3 = sub_mod(sqr_mod(r, p), add_mod(J, mul_mod(2, V, p), p), p);
    u64 Y3 = sub_mod(mul_mod(r, sub_mod(V, X3, p), p), mul_mod(2, mul_mod(S1, J, p), p), p);
    u64 Z3 = mul_mod(sub_mod(sqr_mod(add_mod(P.Z, Q.Z, p), p), add_mod(Z1Z1, Z2Z2, p), p), H, p);
    return {X3, Y3, Z3, false};
}

static inline JacPt ec_mul(JacPt P, u64 k, u64 A, u64 p) {
    JacPt R = {0, 1, 0, true};
    while (k > 0) {
        if (k & 1ULL) R = ec_add(R, P, A, p);
        k >>= 1;
        if (k > 0) P = ec_dbl(P, A, p);
    }
    return R;
}

static inline u64 aff_x(const JacPt& P, u64 p) {
    if (P.inf) return p;
    return mul_mod(P.X, inv_prime(sqr_mod(P.Z, p), p), p);
}

static inline void to_short_weierstrass_mod(i64 a1, i64 a2, i64 a3, i64 a4, i64 a6, u64 p,
                                            u64& b2p, u64& c4p, u64& c6p, u64& Asw, u64& Bsw) {
    u64 a1p = s_mod(a1, p), a2p = s_mod(a2, p), a3p = s_mod(a3, p), a4p = s_mod(a4, p), a6p = s_mod(a6, p);
    b2p = add_mod(sqr_mod(a1p, p), mul_mod(4, a2p, p), p);
    u64 b4p = add_mod(mul_mod(2, a4p, p), mul_mod(a1p, a3p, p), p);
    u64 b6p = add_mod(sqr_mod(a3p, p), mul_mod(4, a6p, p), p);
    c4p = sub_mod(sqr_mod(b2p, p), mul_mod(24 % p, b4p, p), p);
    c6p = sub_mod(add_mod(mul_mod(0ULL, 0, p), mul_mod(36 % p, mul_mod(b2p, b4p, p), p), p),
                  add_mod(cub_mod(b2p, p), mul_mod(216 % p, b6p, p), p), p);
    Asw = mul_mod(sub_mod(0, mul_mod(27 % p, c4p, p), p), inv_prime(1 % p, p), p);
    Bsw = sub_mod(0, mul_mod(54 % p, c6p, p), p);
    (void)Asw;
    Asw = mul_mod(sub_mod(0, mul_mod(27 % p, c4p, p), p), 1, p);
}

static u64 compute_card_Fp_naive(const CurveCfg& E, u64 p) {
    u64 cnt = 1;
    u64 a1p = s_mod(E.a1, p), a2p = s_mod(E.a2, p), a3p = s_mod(E.a3, p), a4p = s_mod(E.a4, p), a6p = s_mod(E.a6, p);
    for (u64 x = 0; x < p; ++x) {
        u64 fx = add_mod(add_mod(cub_mod(x, p), mul_mod(a2p, sqr_mod(x, p), p), p),
                         add_mod(mul_mod(a4p, x, p), a6p, p), p);
        u64 lin = add_mod(mul_mod(a1p, x, p), a3p, p);
        u64 disc_x = add_mod(mul_mod(4 % p, fx, p), sqr_mod(lin, p), p);
        int leg = legendre_sym(disc_x, p);
        cnt += (u64)(1 + leg);
    }
    return cnt;
}

static std::vector<u64> bsgs_curve_cands(u64 A, u64 B, u64 p, u64 lo, u64 hi, int max_trials) {
    u64 range = hi - lo + 1;
    u64 m = (u64)std::ceil(std::sqrt((double)range)) + 1;
    u64 x_cand = 1;
    std::vector<u64> cand;
    int valid_trials = 0;
    for (int step = 0; step < 64 && valid_trials < max_trials && cand.size() != 1; ++step) {
        while (legendre_sym(add_mod(cub_mod(x_cand, p), add_mod(mul_mod(A, x_cand, p), B, p), p), p) != 1) {
            x_cand = (x_cand + 1) % p;
        }
        u64 rhs = add_mod(cub_mod(x_cand, p), add_mod(mul_mod(A, x_cand, p), B, p), p);
        u64 y_cand = mod_sqrt_p(rhs, p);
        JacPt P = {x_cand, y_cand, 1, false};
        x_cand = (x_cand + 1) % p;

        if (ec_mul(P, 2, A, p).inf || ec_mul(P, 3, A, p).inf) continue;
        ++valid_trials;

        std::vector<std::pair<u64, u64>> baby;
        baby.reserve(m + 1);
        JacPt cur = {0, 1, 0, true};
        for (u64 j = 0; j < m; ++j) {
            baby.push_back({aff_x(cur, p), j});
            cur = ec_add(cur, P, A, p);
        }
        std::sort(baby.begin(), baby.end());
        JacPt mP = ec_mul(P, m, A, p);

        u64 max_k = range / m + 2;
        JacPt giant = ec_mul(P, lo, A, p);
        std::vector<u64> matches;
        for (u64 k = 0; k <= max_k; ++k) {
            u64 gx = aff_x(giant, p);
            auto it = std::lower_bound(baby.begin(), baby.end(), std::make_pair(gx, (u64)0));
            while (it != baby.end() && it->first == gx) {
                u64 j = it->second;
                u64 N1 = lo + k * m + j;
                if (N1 >= lo && N1 <= hi && ec_mul(P, N1, A, p).inf) matches.push_back(N1);
                if (j > 0 && lo + k * m >= j) {
                    u64 N2 = lo + k * m - j;
                    if (N2 >= lo && N2 <= hi && ec_mul(P, N2, A, p).inf) matches.push_back(N2);
                }
                ++it;
            }
            giant = ec_add(giant, mP, A, p);
        }
        std::sort(matches.begin(), matches.end());
        matches.erase(std::unique(matches.begin(), matches.end()), matches.end());
        if (cand.empty()) {
            cand = matches;
        } else {
            std::vector<u64> inter;
            std::set_intersection(cand.begin(), cand.end(), matches.begin(), matches.end(), std::back_inserter(inter));
            cand = std::move(inter);
        }
    }
    return cand;
}

static u64 compute_card_Fp(const CurveCfg& E, u64 p) {
    if (p <= 300) return compute_card_Fp_naive(E, p);
    u64 b2p, c4p, c6p, A, B;
    to_short_weierstrass_mod(E.a1, E.a2, E.a3, E.a4, E.a6, p, b2p, c4p, c6p, A, B);
    u64 lo = p + 1 - (u64)(2.0 * std::sqrt((double)p)) - 2;
    u64 hi = p + 1 + (u64)(2.0 * std::sqrt((double)p)) + 2;
    if (lo < 1) lo = 1;

    std::vector<u64> cand = bsgs_curve_cands(A, B, p, lo, hi, 6);
    if (cand.size() == 1) return cand[0];

    // Quadratic twist E': Y^2 = X^3 + d^2 A X + d^3 B with (d/p) = -1, #E + #E' = 2(p+1)
    u64 d = 2;
    while (legendre_sym(d, p) != -1) ++d;
    u64 At = mul_mod(A, sqr_mod(d, p), p);
    u64 Bt = mul_mod(B, cub_mod(d, p), p);
    std::vector<u64> cand_t = bsgs_curve_cands(At, Bt, p, lo, hi, 6);
    std::vector<u64> from_t;
    from_t.reserve(cand_t.size());
    for (auto it = cand_t.rbegin(); it != cand_t.rend(); ++it) {
        u64 ne = 2 * (p + 1) - *it;
        if (ne >= lo && ne <= hi) from_t.push_back(ne);
    }
    if (cand.empty()) {
        cand = std::move(from_t);
    } else if (!from_t.empty()) {
        std::vector<u64> inter;
        std::set_intersection(cand.begin(), cand.end(), from_t.begin(), from_t.end(), std::back_inserter(inter));
        cand = std::move(inter);
    }
    if (cand.size() == 1) return cand[0];

    // Exact deterministic fallback if both E and E' have non-cyclic small exponents
    return compute_card_Fp_naive(E, p);
}

// -----------------------------------------------------------------------------
// O(log p) General-Weierstrass p-adic height h_p(P)/m^2 mod p
// Works seamlessly for m = #E(F_p) (ordinary) AND m = p + 1 (SS D_cris comp1)!
// -----------------------------------------------------------------------------
static u64 hp_div_m2_mod_p(const CurveCfg& E, const PtUVD& pt, u64 p, u64 m_ann) {
    u64 M = p * p;
    u64 u0 = s_mod(pt.u, M);
    u64 v0 = s_mod(pt.v, M);
    u64 d0 = s_mod(pt.d, M);
    u64 scale = 1; // L_tam = 1 for all 8 prime-conductor curves N < 1000

    u64 a1M = s_mod(E.a1, M), a2M = s_mod(E.a2, M), a3M = s_mod(E.a3, M), a4M = s_mod(E.a4, M), a6M = s_mod(E.a6, M);
    u64 d_mod_p = d0 % p;

    if (d_mod_p != 0) {
        u64 p2_num = add_mod(mul_mod(2, v0 % p, p),
                     add_mod(mul_mod(s_mod(E.a1, p), mul_mod(u0 % p, d_mod_p, p), p),
                             mul_mod(s_mod(E.a3, p), cub_mod(d_mod_p, p), p), p), p);
        if (p2_num == 0) {
            u0 = s_mod(pt.u2, M);
            v0 = s_mod(pt.v2, M);
            d0 = s_mod(pt.d2, M);
            d_mod_p = d0 % p;
            scale = 4 % p;
        }
    }

    if (d_mod_p == 0) {
        u64 num = add_mod(mul_mod(2, v0, M), add_mod(mul_mod(a1M, mul_mod(u0, d0, M), M), mul_mod(a3M, cub_mod(d0, M), M), M), M);
        u64 neg_num = sub_mod(0, num, M);
        bool ok = false;
        u64 inv_2u = inv_gcd(mul_mod(2, u0, M), M, ok);
        if (!ok) return 0;
        u64 uu = mul_mod(neg_num, inv_2u, M);
        u64 lu = (sub_mod(1, pow_mod(uu, p - 1, M), M) / p) % p;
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
    if (!ok_p2) return 0;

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

    int msb = 63 - __builtin_clzll(m_ann);
    for (int bit = msb - 1; bit >= 0; --bit) {
        u64 nw[8];
        if (((m_ann >> bit) & 1ULL) == 0) {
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
    if (!ok_phi || !ok_2p2) return 0;
    u64 d_exp = pow_mod(d0, (u128)m_ann * m_ann % (p * (p - 1)), M);
    u64 u = mul_mod(mul_mod(yt_pm3, inv_phi, M), d_exp, M);
    u64 lu = (sub_mod(1, pow_mod(u, p - 1, M), M) / p) % p;
    u64 denom_p = mul_mod(scale, sqr_mod(m_ann % p, p), p);
    return mul_mod(mul_mod(2 % p, lu, p), inv_prime(denom_p, p), p);
}

static u64 compute_reg_div_p2_mod_p(int ci, u64 p, u64 m_ann) {
    u64 h1  = hp_div_m2_mod_p(CURVES[ci], CURVES[ci].pts[0], p, m_ann);
    u64 h2  = hp_div_m2_mod_p(CURVES[ci], CURVES[ci].pts[1], p, m_ann);
    u64 h12 = hp_div_m2_mod_p(CURVES[ci], CURVES[ci].pts[2], p, m_ann);
    u64 inv2 = (p + 1) / 2;
    u64 hp = mul_mod(sub_mod(h12, add_mod(h1, h2, p), p), inv2, p);
    return sub_mod(mul_mod(h1, h2, p), sqr_mod(hp, p), p);
}

// -----------------------------------------------------------------------------
// Fast AVX2 Gather Evaluators:
//   (A) eval_single_curve_avx2: single curve L2-resident (max 249 KiB!)
//   (B) eval_shared_8curves_avx2: shared Euclidean CF across ALL 7 conductors!
// Both also have exact scalar fallbacks for verification in --selftest!
// -----------------------------------------------------------------------------
struct CurveMoments {
    i64 c0;
    i64 c1;
    i64 b2;
};

static std::vector<CurveMoments> eval_shared_scalar(const CurveTables& tbl, uint32_t q, uint32_t cond_mask) {
    const u64 q2 = (u64)q * q;
    const u64 halfQ = q2 / 2;
    const uint32_t half = (q - 1) / 2;
    std::vector<uint32_t> binom2(q, 0);
    for (uint32_t j = 2; j < q; ++j) binom2[j] = (uint32_t)(((u64)j * (j - 1) / 2) % q);

    std::vector<CurveMoments> res(NUM_CURVES, {0, 0, 0});
    for (uint32_t a = 1; a <= half; ++a) {
        u64 bj = pow_mod(a, q, q2);
        u64 aq = mul_mod(bj, q, q2);
        for (uint32_t j = 0; j < q; ++j) {
            u64 x = q2, y = (bj > halfQ) ? (q2 - bj) : bj;
            uint32_t m2[NUM_CONDS] = {0,0,0,0,0,0,0};
            uint32_t m1[NUM_CONDS] = {1,1,1,1,1,1,1};
            int32_t acc[NUM_CURVES] = {0,0,0,0,0,0,0,0};
            while (y != 0) {
                u64 qt = x / y, r = x % y;
                for (int k = 0; k < NUM_CONDS; ++k) {
                    if (!(cond_mask & (1u << k))) continue;
                    uint32_t N = CONDS[k], h = (N + 1) / 2;
                    uint32_t qk = (uint32_t)((((u64)(qt % N)) * m1[k] + m2[k]) % N);
                    uint32_t u = (qk < h) ? qk : (N - qk);
                    uint32_t v = (m1[k] < h) ? m1[k] : (N - m1[k]);
                    if (k < 6) {
                        acc[k] += tbl.T_single[k][(size_t)u * h + v];
                    } else {
                        uint16_t pair = tbl.T_pair997[(size_t)u * 499 + v];
                        acc[6] += (int8_t)(pair & 0xFF);
                        acc[7] += (int8_t)(pair >> 8);
                    }
                    m2[k] = m1[k];
                    m1[k] = qk;
                }
                x = y; y = r;
            }
            for (int ci = 0; ci < NUM_CURVES; ++ci) {
                res[ci].c0 += acc[ci];
                res[ci].c1 = (res[ci].c1 + (i64)j * acc[ci]) % (i64)q;
                res[ci].b2 = (res[ci].b2 + (i64)binom2[j] * acc[ci]) % (i64)q;
            }
            bj += aq;
            if (bj >= q2) bj -= q2;
        }
    }
    for (int ci = 0; ci < NUM_CURVES; ++ci) {
        if (res[ci].c1 < 0) res[ci].c1 += q;
        if (res[ci].b2 < 0) res[ci].b2 += q;
    }
    return res;
}

#if defined(__AVX2__) && defined(__FMA__)
static inline void avx2_barrett_mod(__m256d z, __m256d cN, __m256d invN, __m256d zero, __m256d& out_qk) {
    __m256d qN = _mm256_floor_pd(_mm256_mul_pd(z, invN));
    __m256d qk = _mm256_fnmadd_pd(qN, cN, z);
    qk = _mm256_blendv_pd(qk, _mm256_add_pd(qk, cN), _mm256_cmp_pd(qk, zero, _CMP_LT_OQ));
    qk = _mm256_blendv_pd(qk, _mm256_sub_pd(qk, cN), _mm256_cmp_pd(qk, cN, _CMP_GE_OQ));
    out_qk = qk;
}

static inline __m256i pack_idx8(__m256d i0, __m256d i1) {
    __m128i lo = _mm256_cvttpd_epi32(i0);
    __m128i hi = _mm256_cvttpd_epi32(i1);
    return _mm256_inserti128_si256(_mm256_castsi128_si256(lo), hi, 1);
}
#endif

static CurveMoments eval_single_curve_mt(const CurveTables& tbl, int ci, uint32_t q, unsigned nthreads) {
    const u64 q2 = (u64)q * q;
    const u64 halfQ = q2 / 2;
    const double Q_d = (double)q2;
    const uint32_t half = (q - 1) / 2;
    const uint32_t N = CURVES[ci].N;
    const uint32_t h = tbl.half[ci];
    const int8_t* Tptr = tbl.T_single[ci].data();
    const double cN_s = (double)N;
    const double invN_s = 1.0 / cN_s;
    const double hs_s = (double)h;

    std::vector<uint32_t> binom2(q, 0);
    for (uint32_t j = 2; j < q; ++j) binom2[j] = (uint32_t)(((u64)j * (j - 1) / 2) % q);

    std::atomic<uint32_t> next_a{1};
    std::vector<i64> thr_c0(nthreads, 0), thr_c1(nthreads, 0), thr_b2(nthreads, 0);

    std::vector<std::thread> pool;
    pool.reserve(nthreads);
    for (unsigned tid = 0; tid < nthreads; ++tid) {
        pool.emplace_back([&, tid]() {
            i64 loc_c0 = 0, loc_c1 = 0, loc_b2 = 0;
#if defined(__AVX2__) && defined(__FMA__)
            const __m256d zero = _mm256_setzero_pd();
            const __m256d one  = _mm256_set1_pd(1.0);
            const __m256d cN   = _mm256_set1_pd(cN_s);
            const __m256d invN = _mm256_set1_pd(invN_s);
            const __m256d hs   = _mm256_set1_pd(hs_s);

            alignas(32) double xd[8], yd[8], m2d[8], m1d[8], vd[8];
            alignas(32) int32_t acc[8];
            uint32_t j_cur[8];
            bool valid[8];
            for (int k = 0; k < 8; ++k) {
                xd[k] = 0.0; yd[k] = 0.0; m2d[k] = 0.0; m1d[k] = 1.0; vd[k] = 1.0;
                acc[k] = 0; j_cur[k] = 0; valid[k] = false;
            }

            uint32_t cur_a = 1, end_a = 1, cur_j = q;
            u64 cur_bj = 0, cur_aq = 0;
            bool stream_exhausted = false;

            auto next_fraction = [&](double& out_x, double& out_y, double& out_m2, double& out_m1,
                                     double& out_v, int32_t& out_acc, uint32_t& out_j) -> bool {
                while (true) {
                    while (cur_j >= q) {
                        if (cur_a >= end_a) {
                            loc_c1 %= (i64)q;
                            loc_b2 %= (i64)q;
                            uint32_t a_s = next_a.fetch_add(64, std::memory_order_relaxed);
                            if (a_s > half) { stream_exhausted = true; return false; }
                            cur_a = a_s;
                            end_a = std::min(half + 1, a_s + 64);
                        }
                        cur_bj = pow_mod(cur_a, q, q2);
                        cur_aq = mul_mod(cur_bj, q, q2);
                        cur_j = 0;
                        ++cur_a;
                    }
                    u64 y0 = (cur_bj > halfQ) ? (q2 - cur_bj) : cur_bj;
                    uint32_t j0 = cur_j;
                    u64 step = cur_bj + cur_aq;
                    if (step >= q2) step -= q2;
                    cur_bj = step;
                    ++cur_j;
                    if (y0 == 0) continue;

                    u64 qt0 = q2 / y0, r0 = q2 % y0;
                    uint32_t qk0 = (uint32_t)(qt0 % N);
                    uint32_t u = (qk0 < h) ? qk0 : (N - qk0);
                    int32_t a0 = Tptr[(size_t)u * h + 1];
                    if (r0 == 0) {
                        loc_c0 += a0;
                        loc_c1 += (i64)j0 * a0;
                        loc_b2 += (i64)binom2[j0] * a0;
                        continue;
                    }
                    out_x = (double)y0;
                    out_y = (double)r0;
                    out_m2 = 1.0;
                    out_m1 = (double)qk0;
                    out_v = (double)u;
                    out_acc = a0;
                    out_j = j0;
                    return true;
                }
            };

            __m256d x0 = zero, y0 = zero, qm2_0 = zero, qm1_0 = one, v0 = one;
            __m256d x1 = zero, y1 = zero, qm2_1 = zero, qm1_1 = one, v1 = one;
            __m256i vacc = _mm256_setzero_si256();

            while (true) {
                __m256d gt0 = _mm256_cmp_pd(y0, zero, _CMP_GT_OQ);
                __m256d gt1 = _mm256_cmp_pd(y1, zero, _CMP_GT_OQ);
                int mask0 = _mm256_movemask_pd(gt0), mask1 = _mm256_movemask_pd(gt1);
                int active = mask0 | (mask1 << 4);

                if (active != 0xFF) {
                    _mm256_store_si256((__m256i*)acc, vacc);
                    if (!stream_exhausted) {
                        auto refill = [&](int g, int mg, __m256d& xg, __m256d& yg, __m256d& m2g, __m256d& m1g, __m256d& vg) {
                            if (mg == 0xF) return;
                            int base = g * 4;
                            _mm256_store_pd(xd + base, xg);   _mm256_store_pd(yd + base, yg);
                            _mm256_store_pd(m2d + base, m2g); _mm256_store_pd(m1d + base, m1g);
                            _mm256_store_pd(vd + base, vg);
                            int inact = (~mg) & 0xF;
                            while (inact != 0) {
                                int sub = __builtin_ctz(inact);
                                inact &= (inact - 1);
                                int k = base + sub;
                                if (valid[k]) {
                                    int32_t v = acc[k];
                                    uint32_t jk = j_cur[k];
                                    loc_c0 += v;
                                    loc_c1 += (i64)jk * v;
                                    loc_b2 += (i64)binom2[jk] * v;
                                }
                                double nx, ny, nm2, nm1, nv; int32_t na; uint32_t nj;
                                if (next_fraction(nx, ny, nm2, nm1, nv, na, nj)) {
                                    xd[k] = nx; yd[k] = ny; m2d[k] = nm2; m1d[k] = nm1; vd[k] = nv;
                                    acc[k] = na; j_cur[k] = nj; valid[k] = true;
                                    active |= (1 << k);
                                } else {
                                    xd[k] = 0.0; yd[k] = 0.0; m2d[k] = 0.0; m1d[k] = 1.0; vd[k] = 1.0;
                                    acc[k] = 0; valid[k] = false;
                                }
                            }
                            xg = _mm256_load_pd(xd + base);   yg = _mm256_load_pd(yd + base);
                            m2g = _mm256_load_pd(m2d + base); m1g = _mm256_load_pd(m1d + base);
                            vg = _mm256_load_pd(vd + base);
                        };
                        refill(0, mask0, x0, y0, qm2_0, qm1_0, v0);
                        refill(1, mask1, x1, y1, qm2_1, qm1_1, v1);
                        vacc = _mm256_load_si256((const __m256i*)acc);
                    } else {
                        int inact = (~active) & 0xFF;
                        while (inact != 0) {
                            int k = __builtin_ctz(inact);
                            inact &= (inact - 1);
                            if (valid[k]) {
                                int32_t v = acc[k]; uint32_t jk = j_cur[k];
                                loc_c0 += v; loc_c1 += (i64)jk * v; loc_b2 += (i64)binom2[jk] * v;
                                acc[k] = 0; valid[k] = false;
                            }
                        }
                        if (active == 0) break;
                        vacc = _mm256_load_si256((const __m256i*)acc);
                    }
                }

                if (__builtin_expect(active == 0xFF, 1)) {
                    __m256d a0 = _mm256_floor_pd(_mm256_div_pd(x0, y0));
                    __m256d a1 = _mm256_floor_pd(_mm256_div_pd(x1, y1));

                    __m256d r0 = _mm256_fnmadd_pd(a0, y0, x0);
                    __m256d r1 = _mm256_fnmadd_pd(a1, y1, x1);

                    __m256d z0 = _mm256_fmadd_pd(a0, qm1_0, qm2_0);
                    __m256d z1 = _mm256_fmadd_pd(a1, qm1_1, qm2_1);

                    __m256d qk0, qk1;
                    avx2_barrett_mod(z0, cN, invN, zero, qk0);
                    avx2_barrett_mod(z1, cN, invN, zero, qk1);

                    __m256d u0 = _mm256_min_pd(qk0, _mm256_sub_pd(cN, qk0));
                    __m256d u1 = _mm256_min_pd(qk1, _mm256_sub_pd(cN, qk1));

                    __m256i idx = pack_idx8(_mm256_fmadd_pd(u0, hs, v0), _mm256_fmadd_pd(u1, hs, v1));
                    __m256i raw = _mm256_i32gather_epi32((const int*)Tptr, idx, 1);
                    vacc = _mm256_add_epi32(vacc, _mm256_srai_epi32(_mm256_slli_epi32(raw, 24), 24));

                    x0 = y0; y0 = r0; qm2_0 = qm1_0; qm1_0 = qk0; v0 = u0;
                    x1 = y1; y1 = r1; qm2_1 = qm1_1; qm1_1 = qk1; v1 = u1;
                } else {
                    __m256d g0 = _mm256_cmp_pd(y0, zero, _CMP_GT_OQ);
                    __m256d g1 = _mm256_cmp_pd(y1, zero, _CMP_GT_OQ);

                    __m256d a0 = _mm256_floor_pd(_mm256_div_pd(x0, _mm256_blendv_pd(one, y0, g0)));
                    __m256d a1 = _mm256_floor_pd(_mm256_div_pd(x1, _mm256_blendv_pd(one, y1, g1)));

                    __m256d r0 = _mm256_and_pd(g0, _mm256_fnmadd_pd(a0, y0, x0));
                    __m256d r1 = _mm256_and_pd(g1, _mm256_fnmadd_pd(a1, y1, x1));

                    __m256d z0 = _mm256_fmadd_pd(a0, qm1_0, qm2_0);
                    __m256d z1 = _mm256_fmadd_pd(a1, qm1_1, qm2_1);

                    __m256d qk0, qk1;
                    avx2_barrett_mod(z0, cN, invN, zero, qk0);
                    avx2_barrett_mod(z1, cN, invN, zero, qk1);

                    __m256d u0 = _mm256_min_pd(qk0, _mm256_sub_pd(cN, qk0));
                    __m256d u1 = _mm256_min_pd(qk1, _mm256_sub_pd(cN, qk1));

                    __m256i idx = pack_idx8(_mm256_fmadd_pd(u0, hs, v0), _mm256_fmadd_pd(u1, hs, v1));
                    alignas(32) int32_t ib[8];
                    _mm256_store_si256((__m256i*)ib, idx);
                    _mm256_store_si256((__m256i*)acc, vacc);
                    for (int k = 0; k < 8; ++k) if (active & (1 << k)) acc[k] += Tptr[ib[k]];
                    vacc = _mm256_load_si256((const __m256i*)acc);

                    x0 = y0; y0 = r0; qm2_0 = qm1_0; qm1_0 = qk0; v0 = u0;
                    x1 = y1; y1 = r1; qm2_1 = qm1_1; qm1_1 = qk1; v1 = u1;
                }
            }
            (void)Q_d;
#else
            (void)Q_d;
            while (true) {
                uint32_t a_s = next_a.fetch_add(64, std::memory_order_relaxed);
                if (a_s > half) break;
                uint32_t a_e = std::min(half + 1, a_s + 64);
                for (uint32_t a = a_s; a < a_e; ++a) {
                    u64 bj = pow_mod(a, q, q2);
                    u64 aq = mul_mod(bj, q, q2);
                    for (uint32_t j = 0; j < q; ++j) {
                        u64 x = q2, y = (bj > halfQ) ? (q2 - bj) : bj;
                        uint32_t qm2 = 0, qm1 = 1;
                        int32_t acc = 0;
                        while (y != 0) {
                            u64 qt = x / y, r = x % y;
                            uint32_t qk = (uint32_t)((((u64)(qt % N)) * qm1 + qm2) % N);
                            uint32_t u = (qk < h) ? qk : (N - qk);
                            uint32_t v = (qm1 < h) ? qm1 : (N - qm1);
                            acc += Tptr[(size_t)u * h + v];
                            x = y; y = r; qm2 = qm1; qm1 = qk;
                        }
                        loc_c0 += acc;
                        loc_c1 += (i64)j * acc;
                        loc_b2 += (i64)binom2[j] * acc;
                        bj += aq;
                        if (bj >= q2) bj -= q2;
                    }
                }
                loc_c1 %= (i64)q;
                loc_b2 %= (i64)q;
            }
#endif
            thr_c0[tid] = loc_c0;
            thr_c1[tid] = loc_c1 % (i64)q;
            thr_b2[tid] = loc_b2 % (i64)q;
        });
    }
    for (auto& th : pool) th.join();

    CurveMoments out{0, 0, 0};
    for (unsigned t = 0; t < nthreads; ++t) {
        out.c0 += thr_c0[t];
        out.c1 = (out.c1 + thr_c1[t]) % (i64)q;
        out.b2 = (out.b2 + thr_b2[t]) % (i64)q;
    }
    if (out.c1 < 0) out.c1 += q;
    if (out.b2 < 0) out.b2 += q;
    return out;
}

static std::vector<CurveMoments> eval_shared_8curves_mt(const CurveTables& tbl, uint32_t q,
                                                       uint32_t cond_mask, unsigned nthreads) {
    const u64 q2 = (u64)q * q;
    const u64 halfQ = q2 / 2;
    const uint32_t half = (q - 1) / 2;

    std::vector<uint32_t> binom2(q, 0);
    for (uint32_t j = 2; j < q; ++j) binom2[j] = (uint32_t)(((u64)j * (j - 1) / 2) % q);

    std::atomic<uint32_t> next_a{1};
    std::vector<std::array<i64, NUM_CURVES>> thr_c0(nthreads), thr_c1(nthreads), thr_b2(nthreads);
    for (unsigned t = 0; t < nthreads; ++t) {
        thr_c0[t].fill(0); thr_c1[t].fill(0); thr_b2[t].fill(0);
    }

    std::vector<std::thread> pool;
    pool.reserve(nthreads);
    for (unsigned tid = 0; tid < nthreads; ++tid) {
        pool.emplace_back([&, tid]() {
            i64 loc_c0[NUM_CURVES] = {0}, loc_c1[NUM_CURVES] = {0}, loc_b2[NUM_CURVES] = {0};
#if defined(__AVX2__) && defined(__FMA__)
            const __m256d zero = _mm256_setzero_pd();
            const __m256d one  = _mm256_set1_pd(1.0);
            const int8_t* Tptr[6];
            for (int k = 0; k < 6; ++k) Tptr[k] = tbl.T_single[k].data();
            const uint16_t* T997 = tbl.T_pair997.data();

            // 8 lanes at a time (2 __m256d vectors -> 1 __m256i gather per conductor!)
            alignas(32) double xd[8], yd[8], m2d[NUM_CONDS][8], m1d[NUM_CONDS][8];
            alignas(32) int32_t acc[NUM_CURVES][8];
            uint32_t j_cur[8];
            bool valid[8];
            for (int l = 0; l < 8; ++l) {
                xd[l] = 0.0; yd[l] = 0.0; j_cur[l] = 0; valid[l] = false;
                for (int k = 0; k < NUM_CONDS; ++k) { m2d[k][l] = 0.0; m1d[k][l] = 1.0; }
                for (int c = 0; c < NUM_CURVES; ++c) acc[c][l] = 0;
            }

            uint32_t cur_a = 1, end_a = 1, cur_j = q;
            u64 cur_bj = 0, cur_aq = 0;
            bool stream_exhausted = false;

            auto next_frac8 = [&](int lane) -> bool {
                while (true) {
                    while (cur_j >= q) {
                        if (cur_a >= end_a) {
                            for (int c = 0; c < NUM_CURVES; ++c) {
                                loc_c1[c] %= (i64)q;
                                loc_b2[c] %= (i64)q;
                            }
                            uint32_t a_s = next_a.fetch_add(64, std::memory_order_relaxed);
                            if (a_s > half) { stream_exhausted = true; return false; }
                            cur_a = a_s;
                            end_a = std::min(half + 1, a_s + 64);
                        }
                        cur_bj = pow_mod(cur_a, q, q2);
                        cur_aq = mul_mod(cur_bj, q, q2);
                        cur_j = 0;
                        ++cur_a;
                    }
                    u64 y0 = (cur_bj > halfQ) ? (q2 - cur_bj) : cur_bj;
                    uint32_t j0 = cur_j;
                    u64 step = cur_bj + cur_aq;
                    if (step >= q2) step -= q2;
                    cur_bj = step;
                    ++cur_j;
                    if (y0 == 0) continue;

                    u64 qt0 = q2 / y0, r0 = q2 % y0;
                    int32_t a0[NUM_CURVES] = {0};
                    for (int k = 0; k < NUM_CONDS; ++k) {
                        if (!(cond_mask & (1u << k))) {
                            m2d[k][lane] = 0.0; m1d[k][lane] = 1.0; continue;
                        }
                        uint32_t N = CONDS[k], h = (N + 1) / 2;
                        uint32_t qk0 = (uint32_t)(qt0 % N);
                        uint32_t u = (qk0 < h) ? qk0 : (N - qk0);
                        if (k < 6) {
                            a0[k] = Tptr[k][(size_t)u * h + 1];
                        } else {
                            uint16_t pr = T997[(size_t)u * 499 + 1];
                            a0[6] = (int8_t)(pr & 0xFF);
                            a0[7] = (int8_t)(pr >> 8);
                        }
                        m2d[k][lane] = 1.0;
                        m1d[k][lane] = (double)qk0;
                    }
                    if (r0 == 0) {
                        for (int c = 0; c < NUM_CURVES; ++c) {
                            loc_c0[c] += a0[c];
                            loc_c1[c] += (i64)j0 * a0[c];
                            loc_b2[c] += (i64)binom2[j0] * a0[c];
                        }
                        continue;
                    }
                    xd[lane] = (double)y0;
                    yd[lane] = (double)r0;
                    j_cur[lane] = j0;
                    valid[lane] = true;
                    for (int c = 0; c < NUM_CURVES; ++c) acc[c][lane] = a0[c];
                    return true;
                }
            };

            __m256d x0 = zero, y0 = zero, x1 = zero, y1 = zero;
            __m256d qm2_0[NUM_CONDS], qm1_0[NUM_CONDS], qm2_1[NUM_CONDS], qm1_1[NUM_CONDS];
            for (int k = 0; k < NUM_CONDS; ++k) {
                qm2_0[k] = zero; qm1_0[k] = one; qm2_1[k] = zero; qm1_1[k] = one;
            }
            __m256i vacc[NUM_CURVES];
            for (int c = 0; c < NUM_CURVES; ++c) vacc[c] = _mm256_setzero_si256();

            while (true) {
                __m256d gt0 = _mm256_cmp_pd(y0, zero, _CMP_GT_OQ);
                __m256d gt1 = _mm256_cmp_pd(y1, zero, _CMP_GT_OQ);
                int mask0 = _mm256_movemask_pd(gt0), mask1 = _mm256_movemask_pd(gt1);
                int active = mask0 | (mask1 << 4);

                if (active != 0xFF) {
                    if (mask0 != 0xF) {
                        _mm256_store_pd(xd, x0); _mm256_store_pd(yd, y0);
                        for (int k = 0; k < NUM_CONDS; ++k) {
                            if (!(cond_mask & (1u << k))) continue;
                            _mm256_store_pd(m2d[k], qm2_0[k]); _mm256_store_pd(m1d[k], qm1_0[k]);
                        }
                    }
                    if (mask1 != 0xF) {
                        _mm256_store_pd(xd + 4, x1); _mm256_store_pd(yd + 4, y1);
                        for (int k = 0; k < NUM_CONDS; ++k) {
                            if (!(cond_mask & (1u << k))) continue;
                            _mm256_store_pd(m2d[k] + 4, qm2_1[k]); _mm256_store_pd(m1d[k] + 4, qm1_1[k]);
                        }
                    }
                    for (int c = 0; c < NUM_CURVES; ++c) _mm256_store_si256((__m256i*)acc[c], vacc[c]);

                    int inact = (~active) & 0xFF;
                    while (inact != 0) {
                        int l = __builtin_ctz(inact);
                        inact &= (inact - 1);
                        if (valid[l]) {
                            uint32_t jl = j_cur[l];
                            for (int c = 0; c < NUM_CURVES; ++c) {
                                int32_t v = acc[c][l];
                                loc_c0[c] += v;
                                loc_c1[c] += (i64)jl * v;
                                loc_b2[c] += (i64)binom2[jl] * v;
                            }
                            valid[l] = false;
                            for (int c = 0; c < NUM_CURVES; ++c) acc[c][l] = 0;
                        }
                        if (!stream_exhausted && next_frac8(l)) {
                            active |= (1 << l);
                        } else {
                            xd[l] = 0.0; yd[l] = 0.0;
                            for (int k = 0; k < NUM_CONDS; ++k) { m2d[k][l] = 0.0; m1d[k][l] = 1.0; }
                        }
                    }
                    if (active == 0) break;

                    if (mask0 != 0xF) {
                        x0 = _mm256_load_pd(xd); y0 = _mm256_load_pd(yd);
                        for (int k = 0; k < NUM_CONDS; ++k) {
                            if (!(cond_mask & (1u << k))) continue;
                            qm2_0[k] = _mm256_load_pd(m2d[k]); qm1_0[k] = _mm256_load_pd(m1d[k]);
                        }
                    }
                    if (mask1 != 0xF) {
                        x1 = _mm256_load_pd(xd + 4); y1 = _mm256_load_pd(yd + 4);
                        for (int k = 0; k < NUM_CONDS; ++k) {
                            if (!(cond_mask & (1u << k))) continue;
                            qm2_1[k] = _mm256_load_pd(m2d[k] + 4); qm1_1[k] = _mm256_load_pd(m1d[k] + 4);
                        }
                    }
                    for (int c = 0; c < NUM_CURVES; ++c) vacc[c] = _mm256_load_si256((const __m256i*)acc[c]);
                }

                if (__builtin_expect(active == 0xFF, 1)) {
                    __m256d a0 = _mm256_floor_pd(_mm256_div_pd(x0, y0));
                    __m256d a1 = _mm256_floor_pd(_mm256_div_pd(x1, y1));
                    __m256d r0 = _mm256_fnmadd_pd(a0, y0, x0);
                    __m256d r1 = _mm256_fnmadd_pd(a1, y1, x1);

                    for (int k = 0; k < NUM_CONDS; ++k) {
                        if (!(cond_mask & (1u << k))) continue;
                        const __m256d cNk   = _mm256_broadcast_sd(&tbl.cN[k]);
                        const __m256d invNk = _mm256_broadcast_sd(&tbl.invN[k]);
                        const __m256d hsk   = _mm256_broadcast_sd(&tbl.hstride[k]);
                        __m256d z0 = _mm256_fmadd_pd(a0, qm1_0[k], qm2_0[k]);
                        __m256d z1 = _mm256_fmadd_pd(a1, qm1_1[k], qm2_1[k]);
                        __m256d qk0, qk1;
                        avx2_barrett_mod(z0, cNk, invNk, zero, qk0);
                        avx2_barrett_mod(z1, cNk, invNk, zero, qk1);

                        __m256d u0 = _mm256_min_pd(qk0, _mm256_sub_pd(cNk, qk0));
                        __m256d u1 = _mm256_min_pd(qk1, _mm256_sub_pd(cNk, qk1));
                        __m256d v0 = _mm256_min_pd(qm1_0[k], _mm256_sub_pd(cNk, qm1_0[k]));
                        __m256d v1 = _mm256_min_pd(qm1_1[k], _mm256_sub_pd(cNk, qm1_1[k]));
                        __m256i idx8 = pack_idx8(_mm256_fmadd_pd(u0, hsk, v0), _mm256_fmadd_pd(u1, hsk, v1));
                        if (k < 6) {
                            __m256i raw = _mm256_i32gather_epi32((const int*)Tptr[k], idx8, 1);
                            vacc[k] = _mm256_add_epi32(vacc[k], _mm256_srai_epi32(_mm256_slli_epi32(raw, 24), 24));
                        } else {
                            __m256i raw = _mm256_i32gather_epi32((const int*)T997, idx8, 2);
                            vacc[6] = _mm256_add_epi32(vacc[6], _mm256_srai_epi32(_mm256_slli_epi32(raw, 24), 24));
                            vacc[7] = _mm256_add_epi32(vacc[7], _mm256_srai_epi32(_mm256_slli_epi32(raw, 16), 24));
                        }
                        qm2_0[k] = qm1_0[k]; qm1_0[k] = qk0;
                        qm2_1[k] = qm1_1[k]; qm1_1[k] = qk1;
                    }
                    x0 = y0; y0 = r0;
                    x1 = y1; y1 = r1;
                } else {
                    __m256d g0 = _mm256_cmp_pd(y0, zero, _CMP_GT_OQ);
                    __m256d g1 = _mm256_cmp_pd(y1, zero, _CMP_GT_OQ);
                    __m256d a0 = _mm256_floor_pd(_mm256_div_pd(x0, _mm256_blendv_pd(one, y0, g0)));
                    __m256d a1 = _mm256_floor_pd(_mm256_div_pd(x1, _mm256_blendv_pd(one, y1, g1)));
                    __m256d r0 = _mm256_and_pd(g0, _mm256_fnmadd_pd(a0, y0, x0));
                    __m256d r1 = _mm256_and_pd(g1, _mm256_fnmadd_pd(a1, y1, x1));

                    for (int k = 0; k < NUM_CONDS; ++k) {
                        if (!(cond_mask & (1u << k))) continue;
                        const __m256d cNk   = _mm256_broadcast_sd(&tbl.cN[k]);
                        const __m256d invNk = _mm256_broadcast_sd(&tbl.invN[k]);
                        const __m256d hsk   = _mm256_broadcast_sd(&tbl.hstride[k]);
                        __m256d z0 = _mm256_fmadd_pd(a0, qm1_0[k], qm2_0[k]);
                        __m256d z1 = _mm256_fmadd_pd(a1, qm1_1[k], qm2_1[k]);
                        __m256d qk0, qk1;
                        avx2_barrett_mod(z0, cNk, invNk, zero, qk0);
                        avx2_barrett_mod(z1, cNk, invNk, zero, qk1);

                        __m256d u0 = _mm256_min_pd(qk0, _mm256_sub_pd(cNk, qk0));
                        __m256d u1 = _mm256_min_pd(qk1, _mm256_sub_pd(cNk, qk1));
                        __m256d v0 = _mm256_min_pd(qm1_0[k], _mm256_sub_pd(cNk, qm1_0[k]));
                        __m256d v1 = _mm256_min_pd(qm1_1[k], _mm256_sub_pd(cNk, qm1_1[k]));
                        __m256i idx8 = pack_idx8(_mm256_fmadd_pd(u0, hsk, v0), _mm256_fmadd_pd(u1, hsk, v1));
                        alignas(32) int32_t ib[8];
                        _mm256_store_si256((__m256i*)ib, idx8);
                        if (k < 6) {
                            _mm256_store_si256((__m256i*)acc[k], vacc[k]);
                            for (int l = 0; l < 8; ++l) if (active & (1 << l)) acc[k][l] += Tptr[k][ib[l]];
                            vacc[k] = _mm256_load_si256((const __m256i*)acc[k]);
                        } else {
                            _mm256_store_si256((__m256i*)acc[6], vacc[6]);
                            _mm256_store_si256((__m256i*)acc[7], vacc[7]);
                            for (int l = 0; l < 8; ++l) {
                                if (active & (1 << l)) {
                                    uint16_t pr = T997[ib[l]];
                                    acc[6][l] += (int8_t)(pr & 0xFF);
                                    acc[7][l] += (int8_t)(pr >> 8);
                                }
                            }
                            vacc[6] = _mm256_load_si256((const __m256i*)acc[6]);
                            vacc[7] = _mm256_load_si256((const __m256i*)acc[7]);
                        }
                        qm2_0[k] = qm1_0[k]; qm1_0[k] = qk0;
                        qm2_1[k] = qm1_1[k]; qm1_1[k] = qk1;
                    }
                    x0 = y0; y0 = r0;
                    x1 = y1; y1 = r1;
                }
            }
#else
            while (true) {
                uint32_t a_s = next_a.fetch_add(64, std::memory_order_relaxed);
                if (a_s > half) break;
                uint32_t a_e = std::min(half + 1, a_s + 64);
                for (uint32_t a = a_s; a < a_e; ++a) {
                    u64 bj = pow_mod(a, q, q2);
                    u64 aq = mul_mod(bj, q, q2);
                    for (uint32_t j = 0; j < q; ++j) {
                        u64 x = q2, y = (bj > halfQ) ? (q2 - bj) : bj;
                        uint32_t m2[NUM_CONDS] = {0,0,0,0,0,0,0}, m1[NUM_CONDS] = {1,1,1,1,1,1,1};
                        int32_t acc[NUM_CURVES] = {0};
                        while (y != 0) {
                            u64 qt = x / y, r = x % y;
                            for (int k = 0; k < NUM_CONDS; ++k) {
                                if (!(cond_mask & (1u << k))) continue;
                                uint32_t N = CONDS[k], h = (N + 1) / 2;
                                uint32_t qk = (uint32_t)((((u64)(qt % N)) * m1[k] + m2[k]) % N);
                                uint32_t u = (qk < h) ? qk : (N - qk), v = (m1[k] < h) ? m1[k] : (N - m1[k]);
                                if (k < 6) acc[k] += tbl.T_single[k][(size_t)u * h + v];
                                else {
                                    uint16_t pr = tbl.T_pair997[(size_t)u * 499 + v];
                                    acc[6] += (int8_t)(pr & 0xFF);
                                    acc[7] += (int8_t)(pr >> 8);
                                }
                                m2[k] = m1[k]; m1[k] = qk;
                            }
                            x = y; y = r;
                        }
                        for (int c = 0; c < NUM_CURVES; ++c) {
                            loc_c0[c] += acc[c];
                            loc_c1[c] += (i64)j * acc[c];
                            loc_b2[c] += (i64)binom2[j] * acc[c];
                        }
                        bj += aq;
                        if (bj >= q2) bj -= q2;
                    }
                }
                for (int c = 0; c < NUM_CURVES; ++c) { loc_c1[c] %= q; loc_b2[c] %= q; }
            }
#endif
            for (int c = 0; c < NUM_CURVES; ++c) {
                thr_c0[tid][c] = loc_c0[c];
                thr_c1[tid][c] = loc_c1[c] % (i64)q;
                thr_b2[tid][c] = loc_b2[c] % (i64)q;
            }
        });
    }
    for (auto& th : pool) th.join();

    std::vector<CurveMoments> out(NUM_CURVES, {0, 0, 0});
    for (unsigned t = 0; t < nthreads; ++t) {
        for (int c = 0; c < NUM_CURVES; ++c) {
            out[c].c0 += thr_c0[t][c];
            out[c].c1 = (out[c].c1 + thr_c1[t][c]) % (i64)q;
            out[c].b2 = (out[c].b2 + thr_b2[t][c]) % (i64)q;
        }
    }
    for (int c = 0; c < NUM_CURVES; ++c) {
        if (out[c].c1 < 0) out[c].c1 += q;
        if (out[c].b2 < 0) out[c].b2 += q;
    }
    return out;
}

static std::vector<uint32_t> sieve_primes(uint32_t limit) {
    std::vector<uint8_t> comp(limit + 1, 0);
    std::vector<uint32_t> res;
    for (uint32_t i = 2; (u64)i * i <= limit; ++i) {
        if (!comp[i]) for (uint32_t j = i * i; j <= limit; j += i) comp[j] = 1;
    }
    for (uint32_t i = 5; i <= limit; ++i) if (!comp[i]) res.push_back(i);
    return res;
}

// -----------------------------------------------------------------------------
// Self-test
// -----------------------------------------------------------------------------
static bool run_selftest(const CurveTables& tbl, unsigned nthreads) {
    // 1. Check 8 curves at ordinary primes {5, 7, 11, 13, 17} comparing scalar, AVX2-shared, and AVX2-single
    for (uint32_t p : {5u, 7u, 11u, 13u, 17u}) {
        auto sc = eval_shared_scalar(tbl, p, 0x7F);
        auto av = eval_shared_8curves_mt(tbl, p, 0x7F, nthreads);
        for (int ci = 0; ci < NUM_CURVES; ++ci) {
            u64 Mp = compute_card_Fp(CURVES[ci], p);
            i64 ap = (i64)p + 1 - (i64)Mp;
            auto sg = eval_single_curve_mt(tbl, ci, p, nthreads);
            if (sc[ci].c0 != 0 || sc[ci].c1 != 0 ||
                av[ci].c0 != 0 || av[ci].c1 != 0 || av[ci].b2 != sc[ci].b2 ||
                sg.c0 != 0 || sg.c1 != 0 || sg.b2 != sc[ci].b2) {
                std::fprintf(stderr, "FATAL selftest CF mismatch %s@%u (ap=%lld): sc=(%lld,%lld,%lld) av=(%lld,%lld,%lld) sg=(%lld,%lld,%lld)\n",
                             CURVES[ci].label, p, (long long)ap,
                             (long long)sc[ci].c0, (long long)sc[ci].c1, (long long)sc[ci].b2,
                             (long long)av[ci].c0, (long long)av[ci].c1, (long long)av[ci].b2,
                             (long long)sg.c0, (long long)sg.c1, (long long)sg.b2);
                return false;
            }
            if (Mp % p == 0) {
                std::printf("[selftest ANOM] %s@%u: ap=%lld b2=%lld c0=%lld c1=%lld\n",
                            CURVES[ci].label, p, (long long)ap, (long long)av[ci].b2,
                            (long long)av[ci].c0, (long long)av[ci].c1);
                continue;
            }
            u64 m_ann = (ap == 0) ? (u64)p + 1 : Mp;
            u64 reg_c = compute_reg_div_p2_mod_p(ci, p, m_ann);
            u64 apm1 = s_mod(ap - 1, p);
            u64 rhs = mul_mod(sqr_mod(apm1, p), reg_c, p);
            if ((u64)av[ci].b2 != rhs) {
                std::fprintf(stderr, "FATAL selftest Reg mismatch %s@%u: b2=%lld rhs=%llu\n",
                             CURVES[ci].label, p, (long long)av[ci].b2, (unsigned long long)rhs);
                return false;
            }
        }
    }

    // 2. Check supersingular primes including 709a1@61 (comp1 == 0!) and 389a1@107, 433a1@89
    struct SSCase { int ci; uint32_t p; u64 exp_c2; };
    SSCase ss_cases[] = {
        {0, 107, 43}, // 389a1@107
        {1,  89, 53}, // 433a1@89
        {5,  61,  0}, // 709a1@61 (comp1 degenerate -> both b2 and reg_c are 0!)
        {2, 103, (u64)-1},
        {3,  17, (u64)-1},
        {4,  23, (u64)-1},
        {6,  31, (u64)-1},
        {7,  47, (u64)-1}
    };
    for (const auto& scase : ss_cases) {
        int ci = scase.ci;
        uint32_t p = scase.p;
        u64 Mp = compute_card_Fp(CURVES[ci], p);
        i64 ap = (i64)p + 1 - (i64)Mp;
        if (ap != 0) continue; // only run if indeed ap=0
        auto sg = eval_single_curve_mt(tbl, ci, p, nthreads);
        u64 det1 = compute_reg_div_p2_mod_p(ci, p, p + 1);
        std::printf("[selftest SS] %s@%u: c0=%lld c1=%lld b2=%lld det1=%llu\n",
                    CURVES[ci].label, p, (long long)sg.c0, (long long)sg.c1, (long long)sg.b2,
                    (unsigned long long)det1);
        if (sg.c0 != 0 || sg.c1 != 0 || (u64)sg.b2 != det1) return false;
        if (scase.exp_c2 != (u64)-1 && det1 != scase.exp_c2) return false;
    }

    // 3. Verify BSGS (p > 300) at 389a1@307 and 389a1@599 (SS)
    {
        auto cnt_naive = [](const CurveCfg& E, u64 p) -> u64 {
            u64 cnt = 1;
            u64 a1p = s_mod(E.a1, p), a2p = s_mod(E.a2, p), a3p = s_mod(E.a3, p), a4p = s_mod(E.a4, p), a6p = s_mod(E.a6, p);
            for (u64 x = 0; x < p; ++x) {
                u64 fx = add_mod(add_mod(cub_mod(x, p), mul_mod(a2p, sqr_mod(x, p), p), p),
                                 add_mod(mul_mod(a4p, x, p), a6p, p), p);
                u64 lin = add_mod(mul_mod(a1p, x, p), a3p, p);
                cnt += (u64)(1 + legendre_sym(add_mod(mul_mod(4 % p, fx, p), sqr_mod(lin, p), p), p));
            }
            return cnt;
        };
        for (int ci = 0; ci < NUM_CURVES; ++ci) {
            if (compute_card_Fp(CURVES[ci], 307) != cnt_naive(CURVES[ci], 307)) {
                std::fprintf(stderr, "FATAL BSGS check at %s@307\n", CURVES[ci].label);
                return false;
            }
        }
        if (compute_card_Fp(CURVES[0], 599) != 600) {
            std::fprintf(stderr, "FATAL BSGS check at 389a1@599\n");
            return false;
        }
        u64 det1_599 = compute_reg_div_p2_mod_p(0, 599, 600);
        if (det1_599 != 571) {
            std::fprintf(stderr, "FATAL 389a1@599 reg check: %llu != 571\n", (unsigned long long)det1_599);
            return false;
        }
        // Non-cyclic E(F_1459) = Z/27 x Z/54 on 563a1: must resolve 1458 (ap=2), not 1404!
        if (compute_card_Fp(CURVES[2], 1459) != 1458) {
            std::fprintf(stderr, "FATAL non-cyclic BSGS check at 563a1@1459\n");
            return false;
        }
        if (compute_reg_div_p2_mod_p(2, 1459, 1458) != 94) {
            std::fprintf(stderr, "FATAL reg check at 563a1@1459\n");
            return false;
        }
    }

    std::printf("atlas_supersing_ord --selftest PASSED across all 8 curves (ordinary, SS 709a1@61, BSGS p>300 & non-cyclic 563a1@1459)!\n");
    return true;
}

// -----------------------------------------------------------------------------
// Runner Modes (--ordinary-10k and --supersing-100k) with resume & budget
// -----------------------------------------------------------------------------
static int run_ordinary_10k(const CurveTables& tbl, unsigned nthreads, const std::string& out_path, double max_secs, bool resume) {
    auto t_start = std::chrono::steady_clock::now();
    std::unordered_set<uint32_t> done_p;
    if (resume) {
        std::ifstream fin(out_path);
        std::string line;
        while (std::getline(fin, line)) {
            if (line.rfind("PRIME ", 0) == 0) {
                std::istringstream iss(line.substr(6));
                uint32_t p = 0;
                if (iss >> p) done_p.insert(p);
            }
        }
    }

    std::ofstream fout;
    if (resume && !done_p.empty()) {
        fout.open(out_path, std::ios::app);
        std::printf("[--ordinary-10k] Resuming %zu already completed primes from %s\n", done_p.size(), out_path.c_str());
    } else {
        fout.open(out_path, std::ios::trunc);
        fout << "# Atlas < 10,000 Shared 8-Curve Sweep (389a1..997c1)\n";
        fout << "# Format: PRIME <p> | <curve:kind:ap:b2:rhs:sha> ...\n";
        fout.flush();
    }

    auto primes = sieve_primes(9999);
    for (uint32_t p : primes) {
        if (done_p.count(p)) continue;
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        if (max_secs > 0 && elapsed >= max_secs) {
            std::printf("[--ordinary-10k] Time budget %.1fs reached at p=%u; saved cleanly.\n", max_secs, p);
            fout.flush();
            return 2;
        }

        uint32_t cond_mask = 0;
        for (int ci = 0; ci < NUM_CURVES; ++ci) {
            if (p != CURVES[ci].N) {
                int cond_idx = (ci < 6) ? ci : 6;
                cond_mask |= (1u << cond_idx);
            }
        }
        auto moments = eval_shared_8curves_mt(tbl, p, cond_mask, nthreads);

        std::ostringstream oss;
        oss << "PRIME " << p;
        for (int ci = 0; ci < NUM_CURVES; ++ci) {
            if (p == CURVES[ci].N) {
                oss << " | " << CURVES[ci].label << ":BAD_MULT:0:0:0:SKIP";
                continue;
            }
            if (moments[ci].c0 != 0 || moments[ci].c1 != 0) {
                std::fprintf(stderr, "FATAL CF moment mismatch at %s p=%u: c0=%lld c1=%lld\n",
                             CURVES[ci].label, p, (long long)moments[ci].c0, (long long)moments[ci].c1);
                return 1;
            }
            u64 Mp = compute_card_Fp(CURVES[ci], p);
            i64 ap = (i64)p + 1 - (i64)Mp;
            u64 b2 = (u64)moments[ci].b2;
            if (Mp % p == 0) {
                oss << " | " << CURVES[ci].label << ":ANOM:" << ap << ":" << b2 << ":0:ANOMALOUS";
                continue;
            }
            u64 m_ann = (ap == 0) ? (u64)p + 1 : Mp;
            u64 reg = compute_reg_div_p2_mod_p(ci, p, m_ann);
            u64 apm1 = s_mod(ap - 1, p);
            u64 rhs = mul_mod(sqr_mod(apm1, p), reg, p);
            if (b2 != rhs) {
                std::fprintf(stderr, "FATAL BSD PARITY MISMATCH %s p=%u ap=%lld b2=%llu rhs=%llu\n",
                             CURVES[ci].label, p, (long long)ap, (unsigned long long)b2, (unsigned long long)rhs);
                return 1;
            }
            if (ap == 0) {
                if (rhs == 0) oss << " | " << CURVES[ci].label << ":SS_ZERO:0:" << b2 << ":" << rhs << ":NEED_COMP2";
                else          oss << " | " << CURVES[ci].label << ":SS:" << ap << ":" << b2 << ":" << rhs << ":1";
            } else {
                if (rhs == 0) oss << " | " << CURVES[ci].label << ":DEGEN:" << ap << ":" << b2 << ":" << rhs << ":DEGEN_ORD";
                else {
                    u64 sha = mul_mod(b2, inv_prime(rhs, p), p);
                    if (sha != 1) return 1;
                    oss << " | " << CURVES[ci].label << ":ORD:" << ap << ":" << b2 << ":" << rhs << ":1";
                }
            }
        }
        oss << "\n";
        fout << oss.str();
        fout.flush();
        if (p < 50 || (p % 1000) < 20) {
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
            std::printf("  [ord10k] done up to p=%5u (%.1f s)\n", p, dt);
            std::fflush(stdout);
        }
    }
    double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::printf("COMPLETE: --ordinary-10k finished all %zu primes (< 10,000) across 8 curves in %.1f s!\n",
                primes.size(), tot);
    return 0;
}

static int run_supersing_100k(const CurveTables& tbl, unsigned nthreads, const std::string& out_path,
                              double max_secs, bool resume, bool skip_389a1) {
    auto t_start = std::chrono::steady_clock::now();
    std::set<std::pair<std::string, uint32_t>> done_pairs;
    if (resume) {
        std::ifstream fin(out_path);
        std::string line;
        while (std::getline(fin, line)) {
            if (line.rfind("SS ", 0) == 0) {
                std::istringstream iss(line.substr(3));
                std::string lbl; uint32_t p = 0;
                if (iss >> lbl >> p) done_pairs.insert({lbl, p});
            }
        }
    }

    std::ofstream fout;
    if (resume && !done_pairs.empty()) {
        fout.open(out_path, std::ios::app);
        std::printf("[--supersing-100k] Resuming %zu completed pairs from %s\n", done_pairs.size(), out_path.c_str());
    } else {
        fout.open(out_path, std::ios::trunc);
        fout << "# Atlas < 100,000 Supersingular (a_p = 0) Prime-Conductor Pairs\n";
        fout << "# Format: SS <curve> <p> c0=<c0> c1=<c1> b2=<b2> det1=<det1> status=<STATUS> secs=<dt>\n";
        fout.flush();
    }

    auto primes = sieve_primes(99999);
    int c_start = skip_389a1 ? 1 : 0;
    size_t total_pairs = 0, newly_settled = 0;

    for (uint32_t p : primes) {
        std::vector<int> ss_curves;
        for (int ci = c_start; ci < NUM_CURVES; ++ci) {
            if (p == CURVES[ci].N) continue;
            u64 Mp = compute_card_Fp(CURVES[ci], p);
            if (Mp == (u64)p + 1) {
                ++total_pairs;
                if (!done_pairs.count({CURVES[ci].label, p})) ss_curves.push_back(ci);
            }
        }
        if (ss_curves.empty()) continue;

        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        double est_dt = ((double)p * (double)p) / 2.2e7;
        if (max_secs > 0 && (elapsed >= max_secs || (newly_settled > 0 && elapsed + est_dt > max_secs + 60.0))) {
            std::printf("[--supersing-100k] Time budget %.1fs reached before p=%u (est %.1fs, %zu new done); saved cleanly.\n",
                        max_secs, p, est_dt, newly_settled);
            fout.flush();
            return 2;
        }

        auto tp0 = std::chrono::steady_clock::now();
        std::vector<CurveMoments> res_vec;
        if (ss_curves.size() == 1) {
            int ci = ss_curves[0];
            CurveMoments m = eval_single_curve_mt(tbl, ci, p, nthreads);
            res_vec.resize(NUM_CURVES);
            res_vec[ci] = m;
        } else {
            uint32_t cmask = 0;
            for (int ci : ss_curves) cmask |= (1u << ((ci < 6) ? ci : 6));
            res_vec = eval_shared_8curves_mt(tbl, p, cmask, nthreads);
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - tp0).count();

        for (int ci : ss_curves) {
            const auto& m = res_vec[ci];
            if (m.c0 != 0 || m.c1 != 0) {
                std::fprintf(stderr, "FATAL SS CF mismatch %s@%u: c0=%lld c1=%lld\n",
                             CURVES[ci].label, p, (long long)m.c0, (long long)m.c1);
                return 1;
            }
            u64 det1 = compute_reg_div_p2_mod_p(ci, p, (u64)p + 1);
            if ((u64)m.b2 != det1) {
                std::fprintf(stderr, "FATAL SS PARITY MISMATCH %s@%u: b2=%lld det1=%llu\n",
                             CURVES[ci].label, p, (long long)m.b2, (unsigned long long)det1);
                return 1;
            }
            std::string status = (det1 != 0) ? "SHA1_COMP1" : "SS_COMP1_ZERO_NEED_COMP2";
            std::ostringstream oss;
            oss << "SS " << CURVES[ci].label << " " << p
                << " c0=" << m.c0 << " c1=" << m.c1
                << " b2=" << m.b2 << " det1=" << det1
                << " status=" << status << " secs=" << dt << "\n";
            fout << oss.str();
            fout.flush();
            std::printf("  [SS %s@%5u] b2=%5lld det1=%5llu status=%s (%.2f s)\n",
                        CURVES[ci].label, p, (long long)m.b2, (unsigned long long)det1, status.c_str(), dt);
            std::fflush(stdout);
            ++newly_settled;
        }
    }
    double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::printf("COMPLETE: --supersing-100k finished all %zu active SS pairs in %.1f s!\n", total_pairs, tot);
    return 0;
}

int main(int argc, char** argv) {
    CurveTables tbl;
    tbl.init();
    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());

    bool do_selftest = false, do_ord = false, do_ss = false, resume = false, skip_389 = false;
    double max_secs = 0.0;
    std::string out_path;

    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--selftest") == 0) do_selftest = true;
        else if (std::strcmp(argv[i], "--ordinary-10k") == 0) do_ord = true;
        else if (std::strcmp(argv[i], "--supersing-100k") == 0) do_ss = true;
        else if (std::strcmp(argv[i], "--resume") == 0) resume = true;
        else if (std::strcmp(argv[i], "--skip-389a1") == 0) skip_389 = true;
        else if (std::strcmp(argv[i], "--max-secs") == 0 && i + 1 < argc) max_secs = std::atof(argv[++i]);
        else if (std::strcmp(argv[i], "--out") == 0 && i + 1 < argc) out_path = argv[++i];
    }

    if (do_selftest) return run_selftest(tbl, nthreads) ? 0 : 1;
    if (do_ord) {
        if (out_path.empty()) out_path = "results/atlas_ord10k_results.txt";
        return run_ordinary_10k(tbl, nthreads, out_path, max_secs, resume);
    }
    if (do_ss) {
        if (out_path.empty()) out_path = "results/atlas_supersing_100k_results.txt";
        return run_supersing_100k(tbl, nthreads, out_path, max_secs, resume, skip_389);
    }

    std::fprintf(stderr, "Usage: %s --selftest | --ordinary-10k [--resume --max-secs D --out F] | --supersing-100k [--skip-389a1 --resume --max-secs D --out F]\n", argv[0]);
    return 1;
}
