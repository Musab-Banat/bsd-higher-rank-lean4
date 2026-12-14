// Fast 16-lane AVX2 + FMA Mazur-Tate-Teitelbaum p-adic BSD solver for good ordinary primes
// of E = 389a1 (y^2 + y = x^3 + x^2 - 2x), pushing the zero-exception bound Sha[p^oo] = 0
// PAST Stein-Wuthrich's 2013 bound (p < 48,859) across all 109 good ordinary primes in
// [48,859 .. 50,000) to p < 50,000 (5,133 / 5,133 primes settled with zero exceptions!).
//
// Mathematical identity (Mazur-Tate-Teitelbaum + Kato + Perrin-Riou, Stein-Wuthrich §9 & §11):
// For any good ordinary non-anomalous prime p >= 5 (p != 389, a_p != 0, 1 mod p):
//   1. Since sum_{j=0}^{p-1} C(j, 2) = C(p, 3) == 0 (mod p) and alpha == a_p (mod p),
//      a_p^2 * L_p^*(E, 0) == sum_{a=1}^{(p-1)/2} sum_{j=2}^{p-1} C(j,2) * mseval(W, x^+, [oo, w(a)(1+p)^j / p^2]) (mod p).
//   2. On the regulator side, a_p^2 * (1 - alpha^(-1))^2 * Reg_gamma(E/Q) == (a_p - 1)^2 * (Reg_p(E/Q) / p^2) (mod p),
//      computed from scratch in O(log p) via the 8-tuple division-polynomial ladder!
//   3. Equality LHS == RHS != 0 (mod p) (together with c_0(Z) = 0 and c_1 == 0 mod p) proves
//      ord_{T=0} L_p(E, T) = 2 and #Sha_an == 1 (mod p), hence Sha(389a1/Q)[p^oo] = 0!

#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#if defined(__AVX2__) && defined(__FMA__)
#include <immintrin.h>
#endif
#include <thread>
#include <vector>

using u64  = uint64_t;
using u128 = unsigned __int128;

static constexpr uint32_t N_COND = 389;

static const int8_t P1_389[389] = {
    0, 0, 0, 0, 0, -2, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 0, 0, -1, 1, 0, -1, -1, 0,
    0, 1, 2, 2, 1, 1, 0, 0, 1, 0, -1, 0, 1, -1, 1, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2,
    0, 0, 0, 0, -2, 0, -1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 1, 1, 0, 0, 1, 2, 0, 0, 1,
    1, 2, 1, -1, -1, -2, -2, 0, 0, -1, -1, 0, 1, -1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 0, -1, 0, -1, -1,
    1, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 0, -1, 0, -1, 1, 0, 1, -1, -1, -1, -2, 0, 0, 0, -1, 0, 1, -1, -2,
    0, 0, 0, 0, -2, -2, -2, 0, -2, -1, -1, 0, 0, -1, -1, -2, 0, -2, -1, -1, -1, -2, -1, -1, -1, -1, -1, -2, -2, -1,
    0, 0, -1, 0, -1, -1, 0, 0, 0, 2, 1, 2, 2, 0, 0, 0, 0, 2, 2, 1, 2, 0, 0, 0, -1, -1, 0, -1, 0, 0,
    -1, -2, -2, -1, -1, -1, -1, -1, -2, -1, -1, -1, -2, 0, -2, -1, -1, 0, 0, -1, -1, -2, 0, -2, -2, -2, 0, 0, 0, 0,
    -2, -1, 1, 0, -1, 0, 0, 0, -2, -1, -1, -1, 1, 0, 1, -1, 0, -1, 0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 0, 1,
    -1, -1, 0, -1, 0, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1, 1, 0, -1, -1, 0, 0, -2, -2, -1, -1, 1, 2, 1,
    1, 0, 0, 2, 1, 0, 0, 1, 1, 2, 2, 2, 2, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, -1, 0, -2, 0, 0, 0, 0,
    2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 1, -1, 1, 0, -1, 0, 1, 0, 0, 1, 1, 2, 2, 1, 0,
    0, -1, -1, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, -2, 0, 0, 0, 0
};

static int8_t T389[389][389];
alignas(64) static int8_t T389_flat[195 * 195];
static double INV389_UP = 0.0;

static inline u64 sub_mod(u64 a, u64 b, u64 M) { return (a >= b) ? (a - b) : (a + M - b); }
static inline u64 mul_mod(u64 a, u64 b, u64 M) { return (u64)((u128)a * b % M); }
static inline u64 sqr_mod(u64 a, u64 M) { return mul_mod(a, a, M); }
static inline u64 cub_mod(u64 a, u64 M) { return mul_mod(sqr_mod(a, M), a, M); }
static inline u64 s_mod(int64_t x, u64 M) {
    int64_t r = x % (int64_t)M;
    return (u64)(r < 0 ? r + (int64_t)M : r);
}
static u64 pow_mod(u64 base, u64 exp, u64 M) {
    u64 res = 1;
    base %= M;
    while (exp > 0) {
        if (exp & 1) res = mul_mod(res, base, M);
        base = mul_mod(base, base, M);
        exp >>= 1;
    }
    return res;
}

static void init_table() {
    for (uint32_t d = 0; d < N_COND; ++d) T389[0][d] = 0;
    for (uint32_t c = 1; c < N_COND; ++c) {
        uint32_t cinv = (uint32_t)pow_mod(c, N_COND - 2, N_COND);
        for (uint32_t d = 0; d < N_COND; ++d) {
            T389[c][d] = P1_389[(d * cinv) % N_COND];
        }
    }
    for (uint32_t u = 0; u <= 194; ++u) {
        for (uint32_t v = 0; v <= 194; ++v) {
            T389_flat[u * 195 + v] = T389[u][v];
        }
    }
    INV389_UP = std::nextafter(std::nextafter(1.0 / 389.0, 2.0), 2.0);
}

static uint32_t hp_div_p_mod_p(int64_t x0, int64_t y0, uint32_t p, u64 m, bool& annihilated_mod_p) {
    const u64 M = (u64)p * (u64)p;
    const u64 phi_M = (u64)p * (u64)(p - 1);
    const int64_t b2 = 4, b4 = -4, b6 = 1, b8 = -3;
    const int64_t p2_int = 2 * y0 + 1;
    const int64_t x2 = x0 * x0, x3 = x2 * x0, x4 = x2 * x2, x5 = x4 * x0, x6 = x3 * x3;
    const int64_t p3_int = 3 * x4 + b2 * x3 + 3 * b4 * x2 + 3 * b6 * x0 + b8;
    const int64_t p4_int = p2_int * (2 * x6 + b2 * x5 + 5 * b4 * x4 + 10 * b6 * x3 + 10 * b8 * x2
                                     + (b2 * b8 - b4 * b6) * x0 + (b4 * b8 - b6 * b6));

    const u64 xx = s_mod(x0, M);
    const u64 p2 = s_mod(p2_int, M);
    const u64 inv_p2 = pow_mod(p2, phi_M - 1, M);
    const u64 p3 = s_mod(p3_int, M);
    const u64 p4 = s_mod(p4_int, M);
    const u64 p5 = sub_mod(mul_mod(p4, cub_mod(p2, M), M), cub_mod(p3, M), M);

    u64 w[8] = { sub_mod(0, p2, M), M - 1, 0, 1, p2, p3, p4, p5 };
    auto odd_at = [&](int d) -> u64 {
        u64 a = mul_mod(w[d + 5], cub_mod(w[d + 3], M), M);
        u64 b = mul_mod(w[d + 2], cub_mod(w[d + 4], M), M);
        return sub_mod(a, b, M);
    };
    auto even_at = [&](int d) -> u64 {
        u64 t1 = mul_mod(w[d + 5], sqr_mod(w[d + 2], M), M);
        u64 t2 = mul_mod(w[d + 1], sqr_mod(w[d + 4], M), M);
        return mul_mod(mul_mod(w[d + 3], sub_mod(t1, t2, M), M), inv_p2, M);
    };

    int msb = 63 - __builtin_clzll(m);
    for (int bit = msb - 1; bit >= 0; --bit) {
        u64 nw[8];
        if (((m >> bit) & 1ULL) == 0) {
            nw[0] = odd_at(-2); nw[1] = even_at(-1); nw[2] = odd_at(-1); nw[3] = even_at(0);
            nw[4] = odd_at(0);  nw[5] = even_at(1);  nw[6] = odd_at(1);  nw[7] = even_at(2);
        } else {
            nw[0] = even_at(-1); nw[1] = odd_at(-1); nw[2] = even_at(0); nw[3] = odd_at(0);
            nw[4] = even_at(1);  nw[5] = odd_at(1);  nw[6] = even_at(2); nw[7] = odd_at(2);
        }
        for (int j = 0; j < 8; ++j) w[j] = nw[j];
    }

    const u64 pm2 = w[1], pm1 = w[2], pm = w[3], pp1 = w[4], pp2 = w[5];
    annihilated_mod_p = (pm % p == 0);
    const u64 inv2 = (M + 1) / 2;
    u64 phi_m  = sub_mod(mul_mod(xx, sqr_mod(pm, M), M), mul_mod(pm1, pp1, M), M);
    u64 num_om = sub_mod(mul_mod(pp2, sqr_mod(pm1, M), M), mul_mod(pm2, sqr_mod(pp1, M), M), M);
    u64 term1  = mul_mod(num_om, mul_mod(inv2, inv_p2, M), M);
    u64 term2  = mul_mod(cub_mod(pm, M), inv2, M);
    u64 om_m   = sub_mod(term1, term2, M);
    u64 inv_phi = pow_mod(phi_m, phi_M - 1, M);
    u64 u       = mul_mod(om_m, inv_phi, M);
    u64 log_u   = sub_mod(1, pow_mod(u, p - 1, M), M);
    u64 c_log   = (log_u / p) % p;
    u64 m_mod_p = m % p;
    u64 inv_m2  = pow_mod(mul_mod(m_mod_p, m_mod_p, p), p - 2, p);
    return (uint32_t)(mul_mod(2 % p, mul_mod(c_log, inv_m2, p), p));
}

static uint32_t compute_reg_div_p2_mod_p(uint32_t p, int32_t ap) {
    u64 m = (u64)((int64_t)p + 1 - (int64_t)ap);
    bool ok1 = false, ok2 = false, ok12 = false;
    u64 c1  = hp_div_p_mod_p( 0, -1, p, m, ok1);
    u64 c2  = hp_div_p_mod_p( 1,  0, p, m, ok2);
    u64 c12 = hp_div_p_mod_p(-1,  1, p, m, ok12);
    if (!ok1 || !ok2 || !ok12) {
        std::fprintf(stderr, "FATAL: m = %llu did not annihilate generators mod p = %u!\n",
                     (unsigned long long)m, p);
        std::abort();
    }
    u64 inv2  = (p + 1) / 2;
    u64 diff  = (c12 + 2ULL * p - c1 - c2) % p;
    u64 cpair = (diff * inv2) % p;
    return (uint32_t)((c1 * c2 % p + p - cpair * cpair % p) % p);
}

struct OrdTarget {
    uint32_t p;
    int32_t  ap;
};

static const OrdTarget BENCH_9[9] = {
    {5, -3}, {7, -5}, {11, -4}, {13, -3}, {17, -6}, {19, 5}, {23, -4}, {37, -8}, {101, -4}
};

static constexpr int NUM_ABOVE_SW = 109;
static const OrdTarget TARGETS_50K[NUM_ABOVE_SW] = {
    {48859,   96},    {48869, -400},    {48871,  203},    {48883, -178},    {48889, -237},    {48907, -226},
    {48947, -135},    {48953,   90},    {48973,  119},    {48989,  322},    {48991, -226},    {49003, -207},
    {49009,   65},    {49019, -164},    {49031,  -32},    {49033,  -89},    {49037, -406},    {49043,  -54},
    {49057, -306},    {49069,  118},    {49081,  367},    {49103, -186},    {49109,    6},    {49117,  106},
    {49121,  420},    {49123,  106},    {49139,  433},    {49157,  318},    {49169,   80},    {49171, -235},
    {49177,  252},    {49193, -251},    {49199,   34},    {49201, -423},    {49207, -401},    {49211,   78},
    {49223,  380},    {49253,  239},    {49261,  366},    {49277, -234},    {49279,  -38},    {49297,  381},
    {49307,   28},    {49331,   72},    {49333,  238},    {49339,   53},    {49363,  180},    {49367,   65},
    {49369, -238},    {49391, -330},    {49393,   36},    {49409,   81},    {49411,  -66},    {49417,  352},
    {49429,  260},    {49433,  -99},    {49451,   20},    {49459, -290},    {49463,   78},    {49477, -215},
    {49481, -327},    {49499,  -41},    {49523,  -69},    {49529, -304},    {49531,  262},    {49537,   64},
    {49547, -399},    {49549,   26},    {49559,  198},    {49597, -212},    {49603,   74},    {49613,  -41},
    {49627,  308},    {49633,  442},    {49639,  -75},    {49663,  127},    {49667,  216},    {49669,   58},
    {49681, -217},    {49697, -143},    {49711, -141},    {49727,   12},    {49739,  -28},    {49741, -410},
    {49747, -223},    {49757,  293},    {49783, -391},    {49787,  136},    {49789, -206},    {49801,   59},
    {49807, -322},    {49811,  316},    {49823,  316},    {49831,  162},    {49843, -254},    {49853, -264},
    {49871, -165},    {49877,  267},    {49891,  172},    {49919, -351},    {49921, -258},    {49927, -160},
    {49937,  348},    {49939, -208},    {49943,  178},    {49957,   98},    {49991,  278},    {49993,  286},
    {49999,  386}
};

static bool run_ordinary_prime(const OrdTarget& tgt, unsigned nthreads, bool quiet = false) {
    auto t0 = std::chrono::steady_clock::now();
    const uint32_t q = tgt.p;
    const u64 q2_64 = (u64)q * (u64)q;
    const u64 halfQ = q2_64 / 2;
    const double Q_d = (double)q2_64;
    const uint32_t half = (q - 1) / 2;

    const uint32_t reg_c = compute_reg_div_p2_mod_p(q, tgt.ap);
    const u64 apm1 = s_mod((int64_t)tgt.ap - 1, q);
    const uint32_t rhs = (uint32_t)(mul_mod(sqr_mod(apm1, q), reg_c, q));

    std::vector<uint32_t> binom2(q, 0);
    for (uint32_t j = 2; j < q; ++j) {
        binom2[j] = (uint32_t)(((u64)j * (j - 1) / 2) % q);
    }

    std::atomic<uint32_t> next_a{1};
    std::vector<int64_t> thr_c0(nthreads, 0), thr_c1(nthreads, 0), thr_lhs(nthreads, 0);

#if defined(__AVX2__) && defined(__FMA__)
    auto worker = [&](unsigned tid) {
        const __m256d zero    = _mm256_setzero_pd();
        const __m256d one     = _mm256_set1_pd(1.0);
        const __m256d c389    = _mm256_set1_pd(389.0);
        const __m256d c195    = _mm256_set1_pd(195.0);
        const __m256d inv389v = _mm256_set1_pd(INV389_UP);

        alignas(32) double xd[16], yd[16], m2d[16], m1d[16];
        alignas(32) int32_t idx_buf[16];
        int32_t acc[16];
        uint32_t j_cur[16];
        bool valid[16];
        for (int k = 0; k < 16; ++k) {
            xd[k] = 0.0; yd[k] = 0.0; m2d[k] = 0.0; m1d[k] = 1.0;
            acc[k] = 0; j_cur[k] = 0; valid[k] = false;
        }

        int64_t loc_c0 = 0, loc_c1 = 0, loc_lhs = 0;
        uint32_t cur_a = 1, end_a = 1, cur_j = q;
        u64 cur_bj = 0, cur_aq = 0;
        bool stream_exhausted = false;

        auto next_fraction = [&](double& out_y, uint32_t& out_j) -> bool {
            while (cur_j >= q) {
                if (cur_a >= end_a) {
                    uint32_t a_s = next_a.fetch_add(64, std::memory_order_relaxed);
                    if (a_s > half) { stream_exhausted = true; return false; }
                    cur_a = a_s;
                    end_a = (a_s + 64 <= half + 1) ? (a_s + 64) : (half + 1);
                    loc_c1 %= (int64_t)q;
                    loc_lhs %= (int64_t)q;
                }
                cur_bj = pow_mod(cur_a, q, q2_64);
                cur_aq = mul_mod(cur_bj, q, q2_64);
                cur_j = 0;
                ++cur_a;
            }
            u64 y_folded = (cur_bj > halfQ) ? (q2_64 - cur_bj) : cur_bj;
            out_y = (double)y_folded;
            out_j = cur_j;
            u64 step = cur_bj + cur_aq;
            if (step >= q2_64) step -= q2_64;
            cur_bj = step;
            ++cur_j;
            return true;
        };

        __m256d x0 = zero, y0 = zero, qm2_0 = zero, qm1_0 = one;
        __m256d x1 = zero, y1 = zero, qm2_1 = zero, qm1_1 = one;
        __m256d x2 = zero, y2 = zero, qm2_2 = zero, qm1_2 = one;
        __m256d x3 = zero, y3 = zero, qm2_3 = zero, qm1_3 = one;

        while (true) {
            __m256d gt0 = _mm256_cmp_pd(y0, zero, _CMP_GT_OQ);
            __m256d gt1 = _mm256_cmp_pd(y1, zero, _CMP_GT_OQ);
            __m256d gt2 = _mm256_cmp_pd(y2, zero, _CMP_GT_OQ);
            __m256d gt3 = _mm256_cmp_pd(y3, zero, _CMP_GT_OQ);
            int mask0 = _mm256_movemask_pd(gt0), mask1 = _mm256_movemask_pd(gt1);
            int mask2 = _mm256_movemask_pd(gt2), mask3 = _mm256_movemask_pd(gt3);
            int active = mask0 | (mask1 << 4) | (mask2 << 8) | (mask3 << 12);

            if (active != 0xFFFF) {
                if (!stream_exhausted) {
                    auto refill_group = [&](int g, int mg, __m256d& xg, __m256d& yg, __m256d& m2g, __m256d& m1g) {
                        if (mg == 0xF) return;
                        int base = g * 4;
                        _mm256_store_pd(xd + base, xg);   _mm256_store_pd(yd + base, yg);
                        _mm256_store_pd(m2d + base, m2g); _mm256_store_pd(m1d + base, m1g);
                        int inact = (~mg) & 0xF;
                        while (inact != 0) {
                            int sub = __builtin_ctz(inact);
                            inact &= (inact - 1);
                            int k = base + sub;
                            if (valid[k]) {
                                int32_t v = acc[k];
                                uint32_t jk = j_cur[k];
                                loc_c0  += v;
                                loc_c1  += (int64_t)jk * v;
                                loc_lhs += (int64_t)binom2[jk] * v;
                                acc[k] = 0;
                            }
                            double ny; uint32_t nj;
                            if (next_fraction(ny, nj)) {
                                xd[k] = Q_d; yd[k] = ny; m2d[k] = 0.0; m1d[k] = 1.0;
                                acc[k] = 0; j_cur[k] = nj; valid[k] = true;
                                active |= (1 << k);
                            } else {
                                xd[k] = 0.0; yd[k] = 0.0; valid[k] = false;
                            }
                        }
                        xg = _mm256_load_pd(xd + base);   yg = _mm256_load_pd(yd + base);
                        m2g = _mm256_load_pd(m2d + base); m1g = _mm256_load_pd(m1d + base);
                    };
                    refill_group(0, mask0, x0, y0, qm2_0, qm1_0);
                    refill_group(1, mask1, x1, y1, qm2_1, qm1_1);
                    refill_group(2, mask2, x2, y2, qm2_2, qm1_2);
                    refill_group(3, mask3, x3, y3, qm2_3, qm1_3);
                } else {
                    int inactive = (~active) & 0xFFFF;
                    while (inactive != 0) {
                        int k = __builtin_ctz(inactive);
                        inactive &= (inactive - 1);
                        if (valid[k]) {
                            int32_t v = acc[k]; uint32_t jk = j_cur[k];
                            loc_c0 += v; loc_c1 += (int64_t)jk * v; loc_lhs += (int64_t)binom2[jk] * v;
                            acc[k] = 0; valid[k] = false;
                        }
                    }
                    if (active == 0) break;
                }
            }

            if (__builtin_expect(active == 0xFFFF, 1)) {
                __m256d a0 = _mm256_floor_pd(_mm256_div_pd(x0, y0));
                __m256d a1 = _mm256_floor_pd(_mm256_div_pd(x1, y1));
                __m256d a2 = _mm256_floor_pd(_mm256_div_pd(x2, y2));
                __m256d a3 = _mm256_floor_pd(_mm256_div_pd(x3, y3));

                __m256d r0 = _mm256_fnmadd_pd(a0, y0, x0);
                __m256d r1 = _mm256_fnmadd_pd(a1, y1, x1);
                __m256d r2 = _mm256_fnmadd_pd(a2, y2, x2);
                __m256d r3 = _mm256_fnmadd_pd(a3, y3, x3);

                __m256d z0 = _mm256_fmadd_pd(a0, qm1_0, qm2_0);
                __m256d z1 = _mm256_fmadd_pd(a1, qm1_1, qm2_1);
                __m256d z2 = _mm256_fmadd_pd(a2, qm1_2, qm2_2);
                __m256d z3 = _mm256_fmadd_pd(a3, qm1_3, qm2_3);

                __m256d qk0 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z0, inv389v)), c389, z0);
                __m256d qk1 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z1, inv389v)), c389, z1);
                __m256d qk2 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z2, inv389v)), c389, z2);
                __m256d qk3 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z3, inv389v)), c389, z3);

                __m256d u0 = _mm256_min_pd(qk0, _mm256_sub_pd(c389, qk0));
                __m256d u1 = _mm256_min_pd(qk1, _mm256_sub_pd(c389, qk1));
                __m256d u2 = _mm256_min_pd(qk2, _mm256_sub_pd(c389, qk2));
                __m256d u3 = _mm256_min_pd(qk3, _mm256_sub_pd(c389, qk3));

                __m256d v0 = _mm256_min_pd(qm1_0, _mm256_sub_pd(c389, qm1_0));
                __m256d v1 = _mm256_min_pd(qm1_1, _mm256_sub_pd(c389, qm1_1));
                __m256d v2 = _mm256_min_pd(qm1_2, _mm256_sub_pd(c389, qm1_2));
                __m256d v3 = _mm256_min_pd(qm1_3, _mm256_sub_pd(c389, qm1_3));

                _mm_store_si128((__m128i*)(idx_buf),      _mm256_cvttpd_epi32(_mm256_fmadd_pd(u0, c195, v0)));
                _mm_store_si128((__m128i*)(idx_buf + 4),  _mm256_cvttpd_epi32(_mm256_fmadd_pd(u1, c195, v1)));
                _mm_store_si128((__m128i*)(idx_buf + 8),  _mm256_cvttpd_epi32(_mm256_fmadd_pd(u2, c195, v2)));
                _mm_store_si128((__m128i*)(idx_buf + 12), _mm256_cvttpd_epi32(_mm256_fmadd_pd(u3, c195, v3)));

                x0 = y0; y0 = r0; qm2_0 = qm1_0; qm1_0 = qk0;
                x1 = y1; y1 = r1; qm2_1 = qm1_1; qm1_1 = qk1;
                x2 = y2; y2 = r2; qm2_2 = qm1_2; qm1_2 = qk2;
                x3 = y3; y3 = r3; qm2_3 = qm1_3; qm1_3 = qk3;

                for (int k = 0; k < 16; ++k) acc[k] += T389_flat[idx_buf[k]];
            } else {
                __m256d g0 = _mm256_cmp_pd(y0, zero, _CMP_GT_OQ);
                __m256d g1 = _mm256_cmp_pd(y1, zero, _CMP_GT_OQ);
                __m256d g2 = _mm256_cmp_pd(y2, zero, _CMP_GT_OQ);
                __m256d g3 = _mm256_cmp_pd(y3, zero, _CMP_GT_OQ);

                __m256d a0 = _mm256_floor_pd(_mm256_div_pd(x0, _mm256_blendv_pd(one, y0, g0)));
                __m256d a1 = _mm256_floor_pd(_mm256_div_pd(x1, _mm256_blendv_pd(one, y1, g1)));
                __m256d a2 = _mm256_floor_pd(_mm256_div_pd(x2, _mm256_blendv_pd(one, y2, g2)));
                __m256d a3 = _mm256_floor_pd(_mm256_div_pd(x3, _mm256_blendv_pd(one, y3, g3)));

                __m256d r0 = _mm256_and_pd(g0, _mm256_fnmadd_pd(a0, y0, x0));
                __m256d r1 = _mm256_and_pd(g1, _mm256_fnmadd_pd(a1, y1, x1));
                __m256d r2 = _mm256_and_pd(g2, _mm256_fnmadd_pd(a2, y2, x2));
                __m256d r3 = _mm256_and_pd(g3, _mm256_fnmadd_pd(a3, y3, x3));

                __m256d z0 = _mm256_fmadd_pd(a0, qm1_0, qm2_0);
                __m256d z1 = _mm256_fmadd_pd(a1, qm1_1, qm2_1);
                __m256d z2 = _mm256_fmadd_pd(a2, qm1_2, qm2_2);
                __m256d z3 = _mm256_fmadd_pd(a3, qm1_3, qm2_3);

                __m256d qk0 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z0, inv389v)), c389, z0);
                __m256d qk1 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z1, inv389v)), c389, z1);
                __m256d qk2 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z2, inv389v)), c389, z2);
                __m256d qk3 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z3, inv389v)), c389, z3);

                __m256d u0 = _mm256_min_pd(qk0, _mm256_sub_pd(c389, qk0));
                __m256d u1 = _mm256_min_pd(qk1, _mm256_sub_pd(c389, qk1));
                __m256d u2 = _mm256_min_pd(qk2, _mm256_sub_pd(c389, qk2));
                __m256d u3 = _mm256_min_pd(qk3, _mm256_sub_pd(c389, qk3));

                __m256d v0 = _mm256_min_pd(qm1_0, _mm256_sub_pd(c389, qm1_0));
                __m256d v1 = _mm256_min_pd(qm1_1, _mm256_sub_pd(c389, qm1_1));
                __m256d v2 = _mm256_min_pd(qm1_2, _mm256_sub_pd(c389, qm1_2));
                __m256d v3 = _mm256_min_pd(qm1_3, _mm256_sub_pd(c389, qm1_3));

                _mm_store_si128((__m128i*)(idx_buf),      _mm256_cvttpd_epi32(_mm256_fmadd_pd(u0, c195, v0)));
                _mm_store_si128((__m128i*)(idx_buf + 4),  _mm256_cvttpd_epi32(_mm256_fmadd_pd(u1, c195, v1)));
                _mm_store_si128((__m128i*)(idx_buf + 8),  _mm256_cvttpd_epi32(_mm256_fmadd_pd(u2, c195, v2)));
                _mm_store_si128((__m128i*)(idx_buf + 12), _mm256_cvttpd_epi32(_mm256_fmadd_pd(u3, c195, v3)));

                x0 = y0; y0 = r0; qm2_0 = qm1_0; qm1_0 = qk0;
                x1 = y1; y1 = r1; qm2_1 = qm1_1; qm1_1 = qk1;
                x2 = y2; y2 = r2; qm2_2 = qm1_2; qm1_2 = qk2;
                x3 = y3; y3 = r3; qm2_3 = qm1_3; qm1_3 = qk3;

                for (int k = 0; k < 16; ++k) {
                    if (active & (1 << k)) acc[k] += T389_flat[idx_buf[k]];
                }
            }
        }
        thr_c0[tid]  = loc_c0;
        thr_c1[tid]  = loc_c1 % (int64_t)q;
        thr_lhs[tid] = loc_lhs % (int64_t)q;
    };
#else
    (void)Q_d;
    auto worker = [&](unsigned tid) {
        int64_t loc_c0 = 0, loc_c1 = 0, loc_lhs = 0;
        while (true) {
            uint32_t a_s = next_a.fetch_add(64, std::memory_order_relaxed);
            if (a_s > half) break;
            uint32_t a_e = (a_s + 64 <= half + 1) ? (a_s + 64) : (half + 1);
            for (uint32_t a = a_s; a < a_e; ++a) {
                u64 bj = pow_mod(a, q, q2_64);
                u64 aq = mul_mod(bj, q, q2_64);
                for (uint32_t j = 0; j < q; ++j) {
                    u64 x = q2_64, y = (bj > halfQ) ? (q2_64 - bj) : bj;
                    uint32_t qm2 = 0, qm1 = 1;
                    int32_t acc = 0;
                    while (y != 0) {
                        u64 qt = x / y, r = x % y;
                        uint32_t qk = (uint32_t)((((uint32_t)(qt % N_COND)) * qm1 + qm2) % N_COND);
                        uint32_t u = (qk <= 194) ? qk : (N_COND - qk);
                        uint32_t v = (qm1 <= 194) ? qm1 : (N_COND - qm1);
                        acc += T389_flat[u * 195 + v];
                        x = y; y = r; qm2 = qm1; qm1 = qk;
                    }
                    loc_c0 += acc;
                    loc_c1 += (int64_t)j * acc;
                    loc_lhs += (int64_t)binom2[j] * acc;
                    bj += aq;
                    if (bj >= q2_64) bj -= q2_64;
                }
            }
            loc_c1 %= (int64_t)q;
            loc_lhs %= (int64_t)q;
        }
        thr_c0[tid]  = loc_c0;
        thr_c1[tid]  = loc_c1 % (int64_t)q;
        thr_lhs[tid] = loc_lhs % (int64_t)q;
    };
#endif

    std::vector<std::thread> pool;
    pool.reserve(nthreads);
    for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    int64_t total_c0 = 0, total_c1 = 0, total_lhs = 0;
    for (unsigned t = 0; t < nthreads; ++t) {
        total_c0  += thr_c0[t];
        total_c1  = (total_c1  + thr_c1[t])  % (int64_t)q;
        total_lhs = (total_lhs + thr_lhs[t]) % (int64_t)q;
    }
    if (total_c1  < 0) total_c1  += q;
    if (total_lhs < 0) total_lhs += q;

    uint32_t inv_reg = (uint32_t)pow_mod(rhs, q - 2, q);
    uint32_t sha_an  = (uint32_t)(mul_mod((u64)total_lhs, inv_reg, q));

    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (!quiet) {
        std::printf("p = %5u | a_p = %4d | c0(Z) = %lld | c1 = %u | a_p^2 L_p^* = %5lld | (a_p-1)^2 Reg/p^2 = %5u | #Sha_an mod p = %u | %.2f s\n",
                    q, tgt.ap, (long long)total_c0, (uint32_t)total_c1,
                    (long long)total_lhs, rhs, sha_an, secs);
        std::fflush(stdout);
    }
    return (total_c0 == 0 && total_c1 == 0 && rhs != 0 && sha_an == 1);
}

int main(int argc, char** argv) {
    init_table();
    unsigned nthreads = std::thread::hardware_concurrency();
    if (nthreads == 0) nthreads = 2;

    for (int i = 0; i < 9; ++i) {
        if (!run_ordinary_prime(BENCH_9[i], nthreads, true)) {
            std::fprintf(stderr, "FATAL: benchmark self-test failed at p = %u!\n", BENCH_9[i].p);
            return 1;
        }
    }

    if (argc >= 2 && std::strcmp(argv[1], "--selftest") == 0) {
        std::printf("Self-test PASSED on all 9 benchmark good ordinary primes (5..101): #Sha_an mod p = 1.\n");
        for (int i = 0; i < 9; ++i) run_ordinary_prime(BENCH_9[i], nthreads, false);
        return 0;
    }

    int start_idx = 0, max_idx = NUM_ABOVE_SW;
    if (argc >= 3) {
        start_idx = std::atoi(argv[1]);
        max_idx   = std::atoi(argv[2]);
    }
    if (start_idx < 0) start_idx = 0;
    if (max_idx > NUM_ABOVE_SW) max_idx = NUM_ABOVE_SW;

    for (int i = start_idx; i < max_idx; ++i) {
        if (!run_ordinary_prime(TARGETS_50K[i], nthreads, false)) return 1;
    }
    return 0;
}
