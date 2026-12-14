// Fast multi-threaded Manin-symbol evaluator for E = 389a1 (y^2 + y = x^3 + x^2 - 2x)
// Computes exact Pollack L_p^+(E, T) mod (p, T^3) coefficients for all 28 supersingular
// primes p < 100,000 (extending Stein-Wuthrich, Math. Comp. 82, 2013, Theorem 12.3) and verifies:
//   (1) c_0(P_2) == 0 in Z (exact Hecke U_p^2 = -p identity at a_p = 0)
//   (2) c_1(L_p^+) == 0 (mod p) (analytic rank >= 2)
//   (3) [(1 - phi)^(-2) L_p^*(E, 0)]_{w_E} = -c_2^+(L_p^+) == Reg_gamma[w_E] != 0 (mod p)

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

static constexpr uint32_t N_COND = 389;

// Exact Manin symbol values mseval(W, xplus, [-1/d, 0]) for (1 : d) in P^1(F_389), d = 0..388
// (with d = 0 representing mseval(W, xplus, [oo, 0]) = 0, and (0 : 1) -> P0 = 0).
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
// Symmetry-folded flat table: 195 * 195 = 38,025 bytes (1-instruction movsbl load!)
alignas(64) static int8_t T389_flat[195 * 195];
static double INV389_UP = 0.0;

static uint64_t mod_pow_u64(uint64_t base, uint32_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1) res = (unsigned __int128)res * base % mod;
        base = (unsigned __int128)base * base % mod;
        exp >>= 1;
    }
    return res;
}

static void init_table() {
    for (uint32_t d = 0; d < N_COND; ++d) T389[0][d] = 0;
    for (uint32_t c = 1; c < N_COND; ++c) {
        uint32_t cinv = (uint32_t)mod_pow_u64(c, N_COND - 2, N_COND);
        for (uint32_t d = 0; d < N_COND; ++d) {
            T389[c][d] = P1_389[(d * cinv) % N_COND];
        }
    }
    for (uint32_t u = 0; u <= 194; ++u) {
        for (uint32_t v = 0; v <= 194; ++v) {
            T389_flat[u * 195 + v] = T389[u][v];
        }
    }
    for (uint32_t c = 0; c < N_COND; ++c) {
        uint32_t u = (c <= 194) ? c : (N_COND - c);
        for (uint32_t d = 0; d < N_COND; ++d) {
            uint32_t v = (d <= 194) ? d : (N_COND - d);
            if (T389[c][d] != T389_flat[u * 195 + v]) {
                std::fprintf(stderr, "FATAL symmetry mismatch at (%u, %u)\n", c, d);
                std::abort();
            }
        }
    }
    // Strict upper reciprocal of 389 so floor(z * INV389_UP) == z / 389 for all integers 0 <= z < 2^42
    double inv = 1.0 / 389.0;
    if (std::fma(inv, 389.0, -1.0) <= 0.0) {
        inv = std::nextafter(inv, 1.0);
    }
    INV389_UP = inv;
    // Self-check exactness of floor(z * INV389_UP) at boundary multiples up to 4 * 10^12
    const uint64_t tests[] = {0, 1, 388, 389, 390, 389ULL * 1000000ULL - 1, 389ULL * 1000000ULL,
                              389ULL * 9000000000ULL - 1, 389ULL * 9000000000ULL, 389ULL * 9000000000ULL + 1};
    for (uint64_t z : tests) {
        uint64_t q_fp = (uint64_t)std::floor((double)z * INV389_UP);
        if (q_fp != z / 389ULL) {
            std::fprintf(stderr, "FATAL INV389_UP rounding mismatch at z=%llu\n", (unsigned long long)z);
            std::abort();
        }
    }
}

struct PrimeTarget {
    uint32_t p;
    uint32_t reg_w_mod_p; // Reg_gamma[omega_E] mod p = det(a_ij) / log_p(1+p)^2 mod p
};

static constexpr int NUM_TARGETS = 28;
static const PrimeTarget TARGETS[NUM_TARGETS] = {
    // 17 supersingular primes < 48,859 (Stein-Wuthrich Theorem 12.3):
    {  107,    43},
    {  599,   571},
    { 1049,   101},
    { 2957,   205},
    { 6661,  4828},
    { 8263,  2367},
    { 9397,  6095},
    { 9551,  8422},
    {14633,  3080},
    {15101, 12880},
    {28591, 20205},
    {30671, 29136},
    {30869, 26317},
    {31799, 17362},
    {34781, 21311},
    {36263, 10465},
    {45161, 43704},
    // 11 additional supersingular primes in (48,859 .. 100,000):
    {58631,  5508},
    {61751,  7600},
    {62801, 51559},
    {65003, 52300},
    {66571,  2384},
    {66851, 14811},
    {75431, 55487},
    {79979, 33557},
    {88651, 67801},
    {90227, 27386},
    {94343, 76065},
};

static void run_prime(const PrimeTarget& tgt, unsigned nthreads) {
    auto t0 = std::chrono::steady_clock::now();
    const uint32_t q = tgt.p;
    const uint64_t q2_64 = (uint64_t)q * (uint64_t)q;
    const double Q_d = (double)q2_64;
    const uint32_t half = (q - 1) / 2;

    std::vector<uint32_t> binom2(q, 0);
    for (uint32_t j = 2; j < q; ++j) {
        binom2[j] = (uint32_t)(((uint64_t)j * (j - 1) / 2) % q);
    }

    std::atomic<uint32_t> next_a{1};
    std::vector<int64_t> thr_c0(nthreads, 0);
    std::vector<int64_t> thr_c1(nthreads, 0);
    std::vector<int64_t> thr_lhs(nthreads, 0);

    // 16-lane continuous-refill zero-branch AVX2 + FMA Euclidean worker (with uint64_t scalar fallback):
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

        // Generator state over chunks of `a`
        uint32_t cur_a = 1, end_a = 1, cur_j = q;
        uint64_t cur_bj = 0, cur_aq = 0;
        bool stream_exhausted = false;

        auto next_fraction = [&](double& out_y, uint32_t& out_j) -> bool {
            while (cur_j >= q) {
                if (cur_a >= end_a) {
                    uint32_t a_s = next_a.fetch_add(64, std::memory_order_relaxed);
                    if (a_s > half) {
                        stream_exhausted = true;
                        return false;
                    }
                    cur_a = a_s;
                    end_a = (a_s + 64 <= half + 1) ? (a_s + 64) : (half + 1);
                    // Periodic mod reduction to prevent int64 overflow even at huge q
                    loc_c1 %= (int64_t)q;
                    loc_lhs %= (int64_t)q;
                }
                cur_bj = mod_pow_u64(cur_a, q, q2_64);
                cur_aq = (uint64_t)cur_a * (uint64_t)q;
                cur_j = 0;
                ++cur_a;
            }
            out_y = (double)cur_bj;
            out_j = cur_j;
            uint64_t step = cur_bj + cur_aq;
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
            int mask0 = _mm256_movemask_pd(gt0);
            int mask1 = _mm256_movemask_pd(gt1);
            int mask2 = _mm256_movemask_pd(gt2);
            int mask3 = _mm256_movemask_pd(gt3);
            int active = mask0 | (mask1 << 4) | (mask2 << 8) | (mask3 << 12);

            if (active != 0xFFFF) {
                if (!stream_exhausted) {
                    auto refill_group = [&](int g, int mg, __m256d& xg, __m256d& yg, __m256d& m2g, __m256d& m1g) {
                        if (mg == 0xF) return;
                        int base = g * 4;
                        _mm256_store_pd(xd + base,  xg);  _mm256_store_pd(yd + base,  yg);
                        _mm256_store_pd(m2d + base, m2g); _mm256_store_pd(m1d + base, m1g);
                        int inact = (~mg) & 0xF;
                        while (inact != 0) {
                            int sub = __builtin_ctz(inact);
                            inact &= (inact - 1);
                            int k = base + sub;
                            if (valid[k]) {
                                int32_t v = acc[k];
                                uint32_t jk = j_cur[k];
                                loc_c0 += v;
                                loc_c1 += (int64_t)jk * v;
                                loc_lhs += (int64_t)binom2[jk] * v;
                                acc[k] = 0;
                            }
                            double ny;
                            uint32_t nj;
                            if (next_fraction(ny, nj)) {
                                xd[k] = Q_d; yd[k] = ny; m2d[k] = 0.0; m1d[k] = 1.0;
                                acc[k] = 0; j_cur[k] = nj; valid[k] = true;
                                active |= (1 << k);
                            } else {
                                xd[k] = 0.0; yd[k] = 0.0; valid[k] = false;
                            }
                        }
                        xg  = _mm256_load_pd(xd + base);  yg  = _mm256_load_pd(yd + base);
                        m2g = _mm256_load_pd(m2d + base); m1g = _mm256_load_pd(m1d + base);
                    };
                    refill_group(0, mask0, x0, y0, qm2_0, qm1_0);
                    refill_group(1, mask1, x1, y1, qm2_1, qm1_1);
                    refill_group(2, mask2, x2, y2, qm2_2, qm1_2);
                    refill_group(3, mask3, x3, y3, qm2_3, qm1_3);
                } else {
                    // Drain finished lanes at the very end of the prime
                    int inactive = (~active) & 0xFFFF;
                    while (inactive != 0) {
                        int k = __builtin_ctz(inactive);
                        inactive &= (inactive - 1);
                        if (valid[k]) {
                            int32_t v = acc[k];
                            uint32_t jk = j_cur[k];
                            loc_c0 += v;
                            loc_c1 += (int64_t)jk * v;
                            loc_lhs += (int64_t)binom2[jk] * v;
                            acc[k] = 0;
                            valid[k] = false;
                        }
                    }
                    if (active == 0) break;
                }
            }

            if (__builtin_expect(active == 0xFFFF, 1)) {
                // FAST STEADY-STATE PATH: ALL 16 LANES ACTIVE, ZERO MASKING OR BRANCHES!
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

                for (int k = 0; k < 16; ++k) {
                    acc[k] += T389_flat[idx_buf[k]];
                }
            } else {
                // END-OF-PRIME DRAIN PATH (~25 iterations total per prime!)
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

        thr_c0[tid] = loc_c0;
        thr_c1[tid] = loc_c1 % (int64_t)q;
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
                uint64_t bj = mod_pow_u64(a, q, q2_64);
                uint64_t aq = (uint64_t)a * (uint64_t)q;
                for (uint32_t j = 0; j < q; ++j) {
                    uint64_t x = q2_64, y = bj;
                    uint32_t qm2 = 0, qm1 = 1;
                    int32_t acc = 0;
                    while (y != 0) {
                        uint64_t qt = x / y, r = x % y;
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
        thr_c0[tid] = loc_c0;
        thr_c1[tid] = loc_c1 % (int64_t)q;
        thr_lhs[tid] = loc_lhs % (int64_t)q;
    };
#endif

    std::vector<std::thread> pool;
    pool.reserve(nthreads);
    for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    int64_t total_c0 = 0, total_c1 = 0, total_lhs = 0;
    for (unsigned t = 0; t < nthreads; ++t) {
        total_c0 += thr_c0[t];
        total_c1 = (total_c1 + thr_c1[t]) % (int64_t)q;
        total_lhs = (total_lhs + thr_lhs[t]) % (int64_t)q;
    }
    if (total_c1 < 0) total_c1 += q;
    if (total_lhs < 0) total_lhs += q;

    uint32_t inv_reg = (uint32_t)mod_pow_u64(tgt.reg_w_mod_p, q - 2, q);
    uint32_t sha_an = (uint32_t)((uint64_t)total_lhs * inv_reg % q);

    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    std::printf("p = %5u | c0(Z) = %lld | c1 mod p = %u | -c2^+ mod p = %5lld | Reg_w mod p = %5u | #Sha_an mod p = %u | %.2f s\n",
                q, (long long)total_c0, (uint32_t)total_c1, (long long)total_lhs,
                tgt.reg_w_mod_p, sha_an, secs);
    std::fflush(stdout);
    if (total_c0 != 0 || total_c1 != 0 || sha_an != 1) {
        std::fprintf(stderr, "FATAL: verification failed at supersingular p = %u!\n", q);
        std::exit(1);
    }
}

int main(int argc, char** argv) {
    init_table();
    unsigned nthreads = std::thread::hardware_concurrency();
    if (nthreads == 0) nthreads = 2;
    if (argc >= 2 && std::strcmp(argv[1], "--selftest") == 0) {
        std::printf("Running supersing_all --selftest on %u threads (p = 107, 599)...\n", nthreads);
        for (int i = 0; i < 2; ++i) run_prime(TARGETS[i], nthreads);
        std::printf("supersing_all --selftest PASSED.\n");
        return 0;
    }
    int start_idx = 0;
    int max_idx = NUM_TARGETS;
    if (argc == 2) {
        max_idx = std::atoi(argv[1]);
    } else if (argc >= 3) {
        start_idx = std::atoi(argv[1]);
        max_idx = std::atoi(argv[2]);
    }
    if (start_idx < 0) start_idx = 0;
    if (max_idx > NUM_TARGETS) max_idx = NUM_TARGETS;
    std::printf("Running supersing_all on %u threads for indices [%d, %d)...\n", nthreads, start_idx, max_idx);
    std::fflush(stdout);
    for (int i = start_idx; i < max_idx; ++i) {
        run_prime(TARGETS[i], nthreads);
    }
    return 0;
}
