// Generalized 1-Pass Greenberg-Pollack-Stevens Overconvergent Modular Symbol Solver
// for Arbitrary Prime-Conductor Rank-2 Elliptic Curves E/Q (433a1, 563a1, 571b1, 997c1, ...)
//
// Computes L_p(E, T) mod (p^2, T^3) in O(N * p^2) time and O(N * p) RAM using:
//   (1) Exact Manin continued-fraction table T_N[N][N] loaded from data/p1_*.txt
//       (plus symmetry-folded L2-resident table TN_FOLDED when P1_TAB[N - r] == P1_TAB[r])
//   (2) Weighted Union-Find on S & iota symmetries + acyclic tau-triangle leaf-peeling
//   (3) Multi-threaded Pass-1 U_p evaluation with exact-guarded 16-lane AVX2+FMA
//       (and uint64_t scalar fallback) + atomic seed checkpointing + 100-coset self-check
//   (4) 4-moment p-adic integration mod p^2 verifying c0 = 0, c1 = 0, and
//       c2 == (1 - alpha^(-1))^2 * Reg_gamma(E/Q) != 0 (mod p^2) ==> Sha(E/Q)[p^oo] = 0!

#include <algorithm>
#include <array>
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
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <vector>

static int32_t N_COND = 0;
static uint32_t HALF_N = 0;
static bool SYM_FOLDED = false;
static double INV_N_UP = 0.0;
static std::vector<int16_t> P1_TAB;
static std::vector<int16_t> TN_FLAT;   // N * N
static std::vector<int16_t> TN_FOLDED; // HALF_N * HALF_N (when SYM_FOLDED)
static std::vector<uint16_t> INV_N;

static uint64_t mod_pow_u128(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1) res = (uint64_t)((unsigned __int128)res * base % mod);
        base = (uint64_t)((unsigned __int128)base * base % mod);
        exp >>= 1;
    }
    return res;
}

static int64_t ext_gcd(int64_t a, int64_t b, int64_t& x, int64_t& y) {
    if (b == 0) {
        x = (a >= 0) ? 1 : -1;
        y = 0;
        return (a >= 0) ? a : -a;
    }
    int64_t x1, y1;
    int64_t g = ext_gcd(b, a % b, x1, y1);
    x = y1;
    y = x1 - (a / b) * y1;
    return g;
}

static void load_p1_table(const char* fname) {
    FILE* fp = std::fopen(fname, "r");
    if (!fp) {
        std::fprintf(stderr, "Cannot open %s\n", fname);
        std::exit(1);
    }
    if (std::fscanf(fp, "%d", &N_COND) != 1 || N_COND <= 2) {
        std::fprintf(stderr, "Bad conductor N in %s\n", fname);
        std::exit(1);
    }
    P1_TAB.assign(N_COND, 0);
    for (int i = 0; i < N_COND; ++i) {
        int v = 0;
        if (std::fscanf(fp, "%d", &v) != 1) {
            std::fprintf(stderr, "Truncated %s at %d\n", fname, i);
            std::exit(1);
        }
        P1_TAB[i] = (int16_t)v;
    }
    std::fclose(fp);

    HALF_N = (uint32_t)(N_COND + 1) / 2;
    SYM_FOLDED = true;
    for (int r = 1; r < N_COND; ++r) {
        if (P1_TAB[r] != P1_TAB[N_COND - r]) {
            SYM_FOLDED = false;
            break;
        }
    }
    INV_N_UP = std::nextafter(std::nextafter(1.0 / (double)N_COND, 2.0), 2.0);

    INV_N.assign(N_COND, 0);
    for (int c = 1; c < N_COND; ++c) {
        INV_N[c] = (uint16_t)mod_pow_u128(c, N_COND - 2, N_COND);
    }
    TN_FLAT.assign((size_t)N_COND * N_COND, 0);
    for (int c = 1; c < N_COND; ++c) {
        uint32_t cinv = INV_N[c];
        for (int d = 0; d < N_COND; ++d) {
            TN_FLAT[(size_t)c * N_COND + d] = P1_TAB[(d * cinv) % N_COND];
        }
    }
    if (SYM_FOLDED) {
        TN_FOLDED.assign((size_t)HALF_N * HALF_N, 0);
        for (uint32_t u = 0; u < HALF_N; ++u) {
            for (uint32_t v = 0; v < HALF_N; ++v) {
                TN_FOLDED[(size_t)u * HALF_N + v] = TN_FLAT[(size_t)u * N_COND + v];
            }
        }
    }
}

static inline int32_t cf_eval_coprime_u64(uint64_t num, uint64_t den) {
    const uint32_t N = (uint32_t)N_COND;
    uint64_t x64 = den, y64 = num;
    uint32_t qm2 = 0, qm1 = 1;
    bool pos_sgn = true;
    int32_t acc = 0;
    while (x64 >= (1ULL << 32) && y64 != 0) {
        uint64_t a = x64 / y64;
        uint64_t r = x64 % y64;
        uint32_t a_mod = (a < N) ? (uint32_t)a : (uint32_t)(a % N);
        uint32_t qk = (a_mod * qm1 + qm2) % N;
        uint32_t dk = pos_sgn ? qm1 : (qm1 == 0 ? 0 : N - qm1);
        acc += TN_FLAT[(size_t)qk * N + dk];
        x64 = y64; y64 = r; qm2 = qm1; qm1 = qk; pos_sgn = !pos_sgn;
    }
    uint32_t x = (uint32_t)x64, y = (uint32_t)y64;
    while (y != 0) {
        uint32_t a = x / y;
        uint32_t r = x % y;
        uint32_t a_mod = (__builtin_expect(a < N, 1)) ? a : (a % N);
        uint32_t qk = (a_mod * qm1 + qm2) % N;
        uint32_t dk = pos_sgn ? qm1 : (qm1 == 0 ? 0 : N - qm1);
        acc += TN_FLAT[(size_t)qk * N + dk];
        x = y; y = r; qm2 = qm1; qm1 = qk; pos_sgn = !pos_sgn;
    }
    return acc;
}

static inline int32_t sym2_frac(int64_t num, int64_t den) {
    if (den == 0) return 0;
    if (den < 0) { num = -num; den = -den; }
    int64_t r = num % den;
    if (r < 0) r += den;
    if (r == 0) return 0;
    uint64_t u = (uint64_t)r, v = (uint64_t)den;
    uint64_t g = std::gcd(u, v);
    return cf_eval_coprime_u64(u / g, v / g);
}

struct CosetRep {
    int32_t A, B, C, D;
};

struct Solver {
    uint32_t p;
    uint64_t p2, p3;
    int32_t ap;
    uint64_t alpha_p2, ainv_p2, inv2_p2;
    uint32_t alpha_p, ainv_p, inv2_p, nC;

    std::vector<uint32_t> inv_p_tab;
    std::vector<CosetRep> reps;
    std::vector<uint32_t> m0_tab;
    std::vector<uint32_t> m1_tab;

    inline uint32_t mod_p(int64_t x) const {
        int64_t r = x % (int64_t)p;
        return (uint32_t)(r < 0 ? r + p : r);
    }
    inline uint64_t mod_p2(int64_t x) const {
        int64_t r = x % (int64_t)p2;
        return (uint64_t)(r < 0 ? r + (int64_t)p2 : r);
    }

    inline uint64_t phi_a_mod_p2(int64_t num, int64_t den) const {
        if (den == 0) return 0;
        int32_t s1 = sym2_frac(num, den);
        int32_t s2 = sym2_frac(num * (int64_t)p, den);
        uint64_t v1 = (uint64_t)((unsigned __int128)mod_p2(s1) * inv2_p2 % p2);
        uint64_t v2 = (uint64_t)((unsigned __int128)mod_p2(s2) * inv2_p2 % p2);
        uint64_t sub = (unsigned __int128)v2 * ainv_p2 % p2;
        return (v1 >= sub) ? (v1 - sub) : (v1 + p2 - sub);
    }

    inline uint32_t phi_a_mod_p(int64_t num, int64_t den) const {
        if (den == 0) return 0;
        int32_t s1 = sym2_frac(num, den);
        int32_t s2 = sym2_frac(num * (int64_t)p, den);
        uint32_t v1 = (uint64_t)mod_p(s1) * inv2_p % p;
        uint32_t v2 = (uint64_t)mod_p(s2) * inv2_p % p;
        uint32_t sub = (uint64_t)v2 * ainv_p % p;
        return (v1 >= sub) ? (v1 - sub) : (v1 + p - sub);
    }

    uint32_t direct_m1_coset_scalar(uint32_t idx) const {
        const CosetRep& R = reps[idx];
        if (R.A == 0 && R.B == -1 && R.C == 1 && R.D != 0) {
            uint64_t D_abs = (R.D > 0) ? (uint64_t)R.D : (uint64_t)(-(int64_t)R.D);
            bool neg = (R.D > 0);
            uint64_t pD = (uint64_t)p * D_abs;
            uint32_t d_mod_p = (uint32_t)(D_abs % p);
            uint32_t a_bad = (d_mod_p == 0) ? 0 : (p - inv_p_tab[d_mod_p]);
            int64_t acc = 0;
            uint64_t num = 1 + D_abs;
            for (uint32_t a = 1; a < p; ++a, num += D_abs) {
                int32_t s2;
                if (__builtin_expect(a != a_bad, 1)) {
                    s2 = cf_eval_coprime_u64(num, pD);
                } else {
                    uint64_t num_div_p = num / p;
                    s2 = (num_div_p == D_abs) ? 0 : cf_eval_coprime_u64(num_div_p, D_abs);
                }
                acc += (int64_t)a * s2;
            }
            uint32_t f1 = (uint64_t)mod_p(acc) * inv2_p % p * ainv_p % p;
            return neg ? ((f1 == 0) ? 0 : (p - f1)) : f1;
        }
        int64_t acc = 0;
        for (uint32_t a = 1; a < p; ++a) {
            uint32_t vs = (R.D == 0) ? 0 : phi_a_mod_p((int64_t)R.B + (int64_t)a * R.D, (int64_t)p * R.D);
            uint32_t vr = (R.C == 0) ? 0 : phi_a_mod_p((int64_t)R.A + (int64_t)a * R.C, (int64_t)p * R.C);
            int32_t diff = (int32_t)vs - (int32_t)vr;
            if (diff < 0) diff += p;
            acc = (acc + (int64_t)a * diff) % p;
        }
        return (uint64_t)acc * ainv_p % p;
    }

#if defined(__AVX2__) && defined(__FMA__)
    uint32_t direct_m1_coset_avx2(uint32_t idx) const {
        const CosetRep& R = reps[idx];
        if (!SYM_FOLDED || R.A != 0 || R.B != -1 || R.C != 1 || R.D == 0) {
            return direct_m1_coset_scalar(idx);
        }
        const uint64_t D_abs = (R.D > 0) ? (uint64_t)R.D : (uint64_t)(-(int64_t)R.D);
        const uint64_t pD = (uint64_t)p * D_abs;
        if (pD >= (1ULL << 43)) {
            return direct_m1_coset_scalar(idx);
        }
        const bool neg = (R.D > 0);
        const uint32_t d_mod_p = (uint32_t)(D_abs % p);
        const uint32_t a_bad = (d_mod_p == 0) ? 0 : (p - inv_p_tab[d_mod_p]);

        int64_t total_acc = 0;
        if (a_bad >= 1 && a_bad < p) {
            uint64_t num_bad = 1 + (uint64_t)a_bad * D_abs;
            uint64_t num_div_p = num_bad / p;
            int32_t s2 = (num_div_p == D_abs) ? 0 : cf_eval_coprime_u64(num_div_p, D_abs);
            total_acc += (int64_t)a_bad * s2;
        }

        const __m256d zero   = _mm256_setzero_pd();
        const __m256d one    = _mm256_set1_pd(1.0);
        const __m256d cN     = _mm256_set1_pd((double)N_COND);
        const __m256d cHalfN = _mm256_set1_pd((double)HALF_N);
        const __m256d invNv  = _mm256_set1_pd(INV_N_UP);
        const double pD_d    = (double)pD;

        alignas(32) double xd[16], yd[16], m2d[16], m1d[16];
        alignas(32) int32_t idx_buf[16];
        int32_t acc[16];
        uint32_t a_cur[16];
        bool valid[16];
        for (int k = 0; k < 16; ++k) {
            xd[k] = 0.0; yd[k] = 0.0; m2d[k] = 0.0; m1d[k] = 1.0;
            acc[k] = 0; a_cur[k] = 0; valid[k] = false;
        }

        uint32_t cur_a = 1;
        uint64_t cur_num = 1 + D_abs;
        bool stream_exhausted = (cur_a >= p);

        auto next_frac = [&](double& out_y, uint32_t& out_a) -> bool {
            if (cur_a == a_bad) {
                ++cur_a;
                cur_num += D_abs;
            }
            if (cur_a >= p) {
                stream_exhausted = true;
                return false;
            }
            out_y = (double)cur_num;
            out_a = cur_a;
            ++cur_a;
            cur_num += D_abs;
            return true;
        };

        __m256d x0 = zero, y0 = zero, qm2_0 = zero, qm1_0 = one;
        __m256d x1 = zero, y1 = zero, qm2_1 = zero, qm1_1 = one;
        __m256d x2 = zero, y2 = zero, qm2_2 = zero, qm1_2 = one;
        __m256d x3 = zero, y3 = zero, qm2_3 = zero, qm1_3 = one;

        while (true) {
            int mask0 = _mm256_movemask_pd(_mm256_cmp_pd(y0, zero, _CMP_GT_OQ));
            int mask1 = _mm256_movemask_pd(_mm256_cmp_pd(y1, zero, _CMP_GT_OQ));
            int mask2 = _mm256_movemask_pd(_mm256_cmp_pd(y2, zero, _CMP_GT_OQ));
            int mask3 = _mm256_movemask_pd(_mm256_cmp_pd(y3, zero, _CMP_GT_OQ));
            int active = mask0 | (mask1 << 4) | (mask2 << 8) | (mask3 << 12);

            if (active != 0xFFFF) {
                if (!stream_exhausted) {
                    auto refill_grp = [&](int g, int mg, __m256d& xg, __m256d& yg, __m256d& m2g, __m256d& m1g) {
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
                                total_acc += (int64_t)a_cur[k] * acc[k];
                                acc[k] = 0;
                            }
                            double ny;
                            uint32_t na;
                            if (next_frac(ny, na)) {
                                xd[k] = pD_d; yd[k] = ny; m2d[k] = 0.0; m1d[k] = 1.0;
                                acc[k] = 0; a_cur[k] = na; valid[k] = true;
                                active |= (1 << k);
                            } else {
                                xd[k] = 0.0; yd[k] = 0.0; valid[k] = false;
                            }
                        }
                        xg  = _mm256_load_pd(xd + base);  yg  = _mm256_load_pd(yd + base);
                        m2g = _mm256_load_pd(m2d + base); m1g = _mm256_load_pd(m1d + base);
                    };
                    refill_grp(0, mask0, x0, y0, qm2_0, qm1_0);
                    refill_grp(1, mask1, x1, y1, qm2_1, qm1_1);
                    refill_grp(2, mask2, x2, y2, qm2_2, qm1_2);
                    refill_grp(3, mask3, x3, y3, qm2_3, qm1_3);
                } else {
                    int inact = (~active) & 0xFFFF;
                    while (inact != 0) {
                        int k = __builtin_ctz(inact);
                        inact &= (inact - 1);
                        if (valid[k]) {
                            total_acc += (int64_t)a_cur[k] * acc[k];
                            acc[k] = 0;
                            valid[k] = false;
                        }
                    }
                    if (active == 0) break;
                }
            }

            if (__builtin_expect(active == 0xFFFF, 1)) {
                // Exact-guarded float-reciprocal Euclidean division on all 16 active lanes
                __m256d a0 = _mm256_floor_pd(_mm256_mul_pd(x0, _mm256_cvtps_pd(_mm_rcp_ps(_mm256_cvtpd_ps(y0)))));
                __m256d a1 = _mm256_floor_pd(_mm256_mul_pd(x1, _mm256_cvtps_pd(_mm_rcp_ps(_mm256_cvtpd_ps(y1)))));
                __m256d a2 = _mm256_floor_pd(_mm256_mul_pd(x2, _mm256_cvtps_pd(_mm_rcp_ps(_mm256_cvtpd_ps(y2)))));
                __m256d a3 = _mm256_floor_pd(_mm256_mul_pd(x3, _mm256_cvtps_pd(_mm_rcp_ps(_mm256_cvtpd_ps(y3)))));

                __m256d r0 = _mm256_fnmadd_pd(a0, y0, x0);
                __m256d r1 = _mm256_fnmadd_pd(a1, y1, x1);
                __m256d r2 = _mm256_fnmadd_pd(a2, y2, x2);
                __m256d r3 = _mm256_fnmadd_pd(a3, y3, x3);

                __m256d nm0 = _mm256_cmp_pd(r0, zero, _CMP_LT_OQ);
                __m256d nm1 = _mm256_cmp_pd(r1, zero, _CMP_LT_OQ);
                __m256d nm2 = _mm256_cmp_pd(r2, zero, _CMP_LT_OQ);
                __m256d nm3 = _mm256_cmp_pd(r3, zero, _CMP_LT_OQ);
                a0 = _mm256_sub_pd(a0, _mm256_and_pd(nm0, one)); r0 = _mm256_add_pd(r0, _mm256_and_pd(nm0, y0));
                a1 = _mm256_sub_pd(a1, _mm256_and_pd(nm1, one)); r1 = _mm256_add_pd(r1, _mm256_and_pd(nm1, y1));
                a2 = _mm256_sub_pd(a2, _mm256_and_pd(nm2, one)); r2 = _mm256_add_pd(r2, _mm256_and_pd(nm2, y2));
                a3 = _mm256_sub_pd(a3, _mm256_and_pd(nm3, one)); r3 = _mm256_add_pd(r3, _mm256_and_pd(nm3, y3));

                __m256d gm0 = _mm256_cmp_pd(r0, y0, _CMP_GE_OQ);
                __m256d gm1 = _mm256_cmp_pd(r1, y1, _CMP_GE_OQ);
                __m256d gm2 = _mm256_cmp_pd(r2, y2, _CMP_GE_OQ);
                __m256d gm3 = _mm256_cmp_pd(r3, y3, _CMP_GE_OQ);
                a0 = _mm256_add_pd(a0, _mm256_and_pd(gm0, one)); r0 = _mm256_sub_pd(r0, _mm256_and_pd(gm0, y0));
                a1 = _mm256_add_pd(a1, _mm256_and_pd(gm1, one)); r1 = _mm256_sub_pd(r1, _mm256_and_pd(gm1, y1));
                a2 = _mm256_add_pd(a2, _mm256_and_pd(gm2, one)); r2 = _mm256_sub_pd(r2, _mm256_and_pd(gm2, y2));
                a3 = _mm256_add_pd(a3, _mm256_and_pd(gm3, one)); r3 = _mm256_sub_pd(r3, _mm256_and_pd(gm3, y3));

                __m256d bad0 = _mm256_or_pd(_mm256_cmp_pd(r0, zero, _CMP_LT_OQ), _mm256_cmp_pd(r0, y0, _CMP_GE_OQ));
                __m256d bad1 = _mm256_or_pd(_mm256_cmp_pd(r1, zero, _CMP_LT_OQ), _mm256_cmp_pd(r1, y1, _CMP_GE_OQ));
                __m256d bad2 = _mm256_or_pd(_mm256_cmp_pd(r2, zero, _CMP_LT_OQ), _mm256_cmp_pd(r2, y2, _CMP_GE_OQ));
                __m256d bad3 = _mm256_or_pd(_mm256_cmp_pd(r3, zero, _CMP_LT_OQ), _mm256_cmp_pd(r3, y3, _CMP_GE_OQ));
                if (__builtin_expect(_mm256_movemask_pd(_mm256_or_pd(_mm256_or_pd(bad0, bad1), _mm256_or_pd(bad2, bad3))) != 0, 0)) {
                    if (_mm256_movemask_pd(bad0)) { a0 = _mm256_floor_pd(_mm256_div_pd(x0, y0)); r0 = _mm256_fnmadd_pd(a0, y0, x0); }
                    if (_mm256_movemask_pd(bad1)) { a1 = _mm256_floor_pd(_mm256_div_pd(x1, y1)); r1 = _mm256_fnmadd_pd(a1, y1, x1); }
                    if (_mm256_movemask_pd(bad2)) { a2 = _mm256_floor_pd(_mm256_div_pd(x2, y2)); r2 = _mm256_fnmadd_pd(a2, y2, x2); }
                    if (_mm256_movemask_pd(bad3)) { a3 = _mm256_floor_pd(_mm256_div_pd(x3, y3)); r3 = _mm256_fnmadd_pd(a3, y3, x3); }
                }

                // Reduce a_mod = a mod N first so a_mod * qm1 + qm2 < N^2 < 2^20
                __m256d am0 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(a0, invNv)), cN, a0);
                __m256d am1 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(a1, invNv)), cN, a1);
                __m256d am2 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(a2, invNv)), cN, a2);
                __m256d am3 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(a3, invNv)), cN, a3);
                am0 = _mm256_add_pd(am0, _mm256_and_pd(_mm256_cmp_pd(am0, zero, _CMP_LT_OQ), cN));
                am1 = _mm256_add_pd(am1, _mm256_and_pd(_mm256_cmp_pd(am1, zero, _CMP_LT_OQ), cN));
                am2 = _mm256_add_pd(am2, _mm256_and_pd(_mm256_cmp_pd(am2, zero, _CMP_LT_OQ), cN));
                am3 = _mm256_add_pd(am3, _mm256_and_pd(_mm256_cmp_pd(am3, zero, _CMP_LT_OQ), cN));

                __m256d z0 = _mm256_fmadd_pd(am0, qm1_0, qm2_0);
                __m256d z1 = _mm256_fmadd_pd(am1, qm1_1, qm2_1);
                __m256d z2 = _mm256_fmadd_pd(am2, qm1_2, qm2_2);
                __m256d z3 = _mm256_fmadd_pd(am3, qm1_3, qm2_3);

                __m256d qk0 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z0, invNv)), cN, z0);
                __m256d qk1 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z1, invNv)), cN, z1);
                __m256d qk2 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z2, invNv)), cN, z2);
                __m256d qk3 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z3, invNv)), cN, z3);

                __m256d u0 = _mm256_min_pd(qk0, _mm256_sub_pd(cN, qk0));
                __m256d u1 = _mm256_min_pd(qk1, _mm256_sub_pd(cN, qk1));
                __m256d u2 = _mm256_min_pd(qk2, _mm256_sub_pd(cN, qk2));
                __m256d u3 = _mm256_min_pd(qk3, _mm256_sub_pd(cN, qk3));

                __m256d v0 = _mm256_min_pd(qm1_0, _mm256_sub_pd(cN, qm1_0));
                __m256d v1 = _mm256_min_pd(qm1_1, _mm256_sub_pd(cN, qm1_1));
                __m256d v2 = _mm256_min_pd(qm1_2, _mm256_sub_pd(cN, qm1_2));
                __m256d v3 = _mm256_min_pd(qm1_3, _mm256_sub_pd(cN, qm1_3));

                _mm_store_si128((__m128i*)(idx_buf),      _mm256_cvttpd_epi32(_mm256_fmadd_pd(u0, cHalfN, v0)));
                _mm_store_si128((__m128i*)(idx_buf + 4),  _mm256_cvttpd_epi32(_mm256_fmadd_pd(u1, cHalfN, v1)));
                _mm_store_si128((__m128i*)(idx_buf + 8),  _mm256_cvttpd_epi32(_mm256_fmadd_pd(u2, cHalfN, v2)));
                _mm_store_si128((__m128i*)(idx_buf + 12), _mm256_cvttpd_epi32(_mm256_fmadd_pd(u3, cHalfN, v3)));

                x0 = y0; y0 = r0; qm2_0 = qm1_0; qm1_0 = qk0;
                x1 = y1; y1 = r1; qm2_1 = qm1_1; qm1_1 = qk1;
                x2 = y2; y2 = r2; qm2_2 = qm1_2; qm1_2 = qk2;
                x3 = y3; y3 = r3; qm2_3 = qm1_3; qm1_3 = qk3;

                for (int k = 0; k < 16; ++k) acc[k] += TN_FOLDED[idx_buf[k]];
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

                __m256d am0 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(a0, invNv)), cN, a0);
                __m256d am1 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(a1, invNv)), cN, a1);
                __m256d am2 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(a2, invNv)), cN, a2);
                __m256d am3 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(a3, invNv)), cN, a3);
                am0 = _mm256_add_pd(am0, _mm256_and_pd(_mm256_cmp_pd(am0, zero, _CMP_LT_OQ), cN));
                am1 = _mm256_add_pd(am1, _mm256_and_pd(_mm256_cmp_pd(am1, zero, _CMP_LT_OQ), cN));
                am2 = _mm256_add_pd(am2, _mm256_and_pd(_mm256_cmp_pd(am2, zero, _CMP_LT_OQ), cN));
                am3 = _mm256_add_pd(am3, _mm256_and_pd(_mm256_cmp_pd(am3, zero, _CMP_LT_OQ), cN));

                __m256d z0 = _mm256_fmadd_pd(am0, qm1_0, qm2_0);
                __m256d z1 = _mm256_fmadd_pd(am1, qm1_1, qm2_1);
                __m256d z2 = _mm256_fmadd_pd(am2, qm1_2, qm2_2);
                __m256d z3 = _mm256_fmadd_pd(am3, qm1_3, qm2_3);

                __m256d qk0 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z0, invNv)), cN, z0);
                __m256d qk1 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z1, invNv)), cN, z1);
                __m256d qk2 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z2, invNv)), cN, z2);
                __m256d qk3 = _mm256_fnmadd_pd(_mm256_floor_pd(_mm256_mul_pd(z3, invNv)), cN, z3);

                __m256d u0 = _mm256_min_pd(qk0, _mm256_sub_pd(cN, qk0));
                __m256d u1 = _mm256_min_pd(qk1, _mm256_sub_pd(cN, qk1));
                __m256d u2 = _mm256_min_pd(qk2, _mm256_sub_pd(cN, qk2));
                __m256d u3 = _mm256_min_pd(qk3, _mm256_sub_pd(cN, qk3));

                __m256d v0 = _mm256_min_pd(qm1_0, _mm256_sub_pd(cN, qm1_0));
                __m256d v1 = _mm256_min_pd(qm1_1, _mm256_sub_pd(cN, qm1_1));
                __m256d v2 = _mm256_min_pd(qm1_2, _mm256_sub_pd(cN, qm1_2));
                __m256d v3 = _mm256_min_pd(qm1_3, _mm256_sub_pd(cN, qm1_3));

                _mm_store_si128((__m128i*)(idx_buf),      _mm256_cvttpd_epi32(_mm256_fmadd_pd(u0, cHalfN, v0)));
                _mm_store_si128((__m128i*)(idx_buf + 4),  _mm256_cvttpd_epi32(_mm256_fmadd_pd(u1, cHalfN, v1)));
                _mm_store_si128((__m128i*)(idx_buf + 8),  _mm256_cvttpd_epi32(_mm256_fmadd_pd(u2, cHalfN, v2)));
                _mm_store_si128((__m128i*)(idx_buf + 12), _mm256_cvttpd_epi32(_mm256_fmadd_pd(u3, cHalfN, v3)));

                x0 = y0; y0 = r0; qm2_0 = qm1_0; qm1_0 = qk0;
                x1 = y1; y1 = r1; qm2_1 = qm1_1; qm1_1 = qk1;
                x2 = y2; y2 = r2; qm2_2 = qm1_2; qm1_2 = qk2;
                x3 = y3; y3 = r3; qm2_3 = qm1_3; qm1_3 = qk3;

                for (int k = 0; k < 16; ++k) {
                    if (active & (1 << k)) acc[k] += TN_FOLDED[idx_buf[k]];
                }
            }
        }
        uint32_t f1 = (uint64_t)mod_p(total_acc) * inv2_p % p * ainv_p % p;
        return neg ? ((f1 == 0) ? 0 : (p - f1)) : f1;
    }
#endif

    inline uint32_t direct_m1_coset(uint32_t idx) const {
#if defined(__AVX2__) && defined(__FMA__)
        return direct_m1_coset_avx2(idx);
#else
        return direct_m1_coset_scalar(idx);
#endif
    }

    inline void decompose_m1(int64_t mA, int64_t mB, int64_t mC, int64_t mD,
                             uint32_t& idx, uint32_t& c0, uint32_t& k1) const {
        int32_t cN = (int32_t)(mC % N_COND); if (cN < 0) cN += N_COND;
        int32_t dN = (int32_t)(mD % N_COND); if (dN < 0) dN += N_COND;
        int32_t cp = (int32_t)(mC % (int64_t)p); if (cp < 0) cp += p;
        int32_t dp = (int32_t)(mD % (int64_t)p); if (dp < 0) dp += p;
        uint32_t iN = (cN == 0) ? (uint32_t)N_COND : ((uint32_t)dN * INV_N[cN]) % N_COND;
        uint32_t ip = (cp == 0) ? p : (uint32_t)(((uint64_t)dp * inv_p_tab[cp]) % p);
        idx = iN * (p + 1) + ip;

        uint32_t gA, gB;
        if (__builtin_expect(iN < (uint32_t)N_COND && ip < p, 1)) {
            gA = mod_p((mA % (int64_t)p) * (int64_t)ip - mB);
            gB = mod_p(mA);
        } else {
            const CosetRep& R = reps[idx];
            gA = mod_p(mA * R.D - mB * R.C);
            gB = mod_p(-mA * R.B + mB * R.A);
        }
        uint32_t neg_gAgB = (gA == 0 || gB == 0) ? 0 : (p - (uint32_t)((uint64_t)gA * gB % p));
        c0 = (uint32_t)((uint64_t)neg_gAgB * m0_tab[idx] % p);
        k1 = (uint32_t)((uint64_t)gA * gA % p);
    }

    inline void decompose_m1_mod(uint32_t pk_p, uint32_t pm1_p,
                                 uint32_t qk_N, uint32_t qm1_N,
                                 uint32_t qk_p, uint32_t qm1_p,
                                 bool pos_sgn,
                                 uint32_t& idx, uint32_t& c0, uint32_t& k1) const {
        const uint32_t N = (uint32_t)N_COND;
        uint32_t cN = qk_N;
        uint32_t dN = pos_sgn ? qm1_N : (qm1_N == 0 ? 0 : N - qm1_N);
        uint32_t cp = qk_p;
        uint32_t dp = pos_sgn ? qm1_p : (qm1_p == 0 ? 0 : p - qm1_p);
        uint32_t iN = (cN == 0) ? N : (dN * INV_N[cN]) % N;
        uint32_t ip = (cp == 0) ? p : (uint32_t)(((uint64_t)dp * inv_p_tab[cp]) % p);
        idx = iN * (p + 1) + ip;

        uint32_t mA_p = pk_p;
        uint32_t mB_p = pos_sgn ? pm1_p : (pm1_p == 0 ? 0 : p - pm1_p);
        uint32_t gA, gB;
        if (__builtin_expect(iN < N && ip < p, 1)) {
            int64_t diff = (int64_t)mA_p * ip - (int64_t)mB_p;
            gA = mod_p(diff);
            gB = mA_p;
        } else {
            const CosetRep& R = reps[idx];
            gA = mod_p((int64_t)mA_p * R.D - (int64_t)mB_p * R.C);
            gB = mod_p(-(int64_t)mA_p * R.B + (int64_t)mB_p * R.A);
        }
        uint32_t neg_gAgB = (gA == 0 || gB == 0) ? 0 : (p - (uint32_t)((uint64_t)gA * gB % p));
        c0 = (uint32_t)((uint64_t)neg_gAgB * m0_tab[idx] % p);
        k1 = (uint32_t)((uint64_t)gA * gA % p);
    }

    struct NTTPlan {
        uint32_t P;
        uint32_t pinv; // P * pinv == -1 (mod 2^32)
        size_t n;
        std::vector<size_t> rev;
        std::vector<uint32_t> tw_fwd; // mont_enc(w) indexed at [half + j]
        std::vector<uint32_t> tw_inv;

        static uint32_t compute_pinv_neg(uint32_t P) {
            uint32_t y = 1;
            for (int i = 0; i < 5; ++i) y *= (2U - P * y);
            return (uint32_t)(0U - y);
        }

        void init(size_t len, uint32_t modP, uint32_t prim_g) {
            P = modP;
            pinv = compute_pinv_neg(P);
            n = len;
            int lg = 0;
            while ((1ULL << lg) < n) ++lg;
            rev.resize(n);
            for (size_t i = 0; i < n; ++i) {
                rev[i] = (i == 0) ? 0 : ((rev[i >> 1] >> 1) | ((i & 1) << (lg - 1)));
            }
            tw_fwd.resize(n, 0);
            tw_inv.resize(n, 0);
            for (size_t half = 1; half < n; half <<= 1) {
                uint64_t wlen = mod_pow_u128(prim_g, (P - 1) / (half << 1), P);
                uint64_t wlen_inv = mod_pow_u128(wlen, P - 2, P);
                uint64_t wf = 1, wi = 1;
                for (size_t j = 0; j < half; ++j) {
                    tw_fwd[half + j] = (uint32_t)((wf << 32) % P);
                    tw_inv[half + j] = (uint32_t)((wi << 32) % P);
                    wf = wf * wlen % P;
                    wi = wi * wlen_inv % P;
                }
            }
        }

        inline uint32_t mont_mul_sc(uint32_t a, uint32_t b) const {
            uint64_t t = (uint64_t)a * b;
            uint32_t m = (uint32_t)t * pinv;
            uint32_t u = (uint32_t)((t + (uint64_t)m * P) >> 32);
            return (u >= P) ? (u - P) : u;
        }

        void transform_scalar(uint32_t* a, bool inv) const {
            for (size_t i = 0; i < n; ++i) {
                if (i < rev[i]) std::swap(a[i], a[rev[i]]);
            }
            const uint32_t* tw = inv ? tw_inv.data() : tw_fwd.data();
            for (size_t half = 1; half < n; half <<= 1) {
                size_t len = half << 1;
                const uint32_t* tws = tw + half;
                for (size_t i = 0; i < n; i += len) {
                    for (size_t j = 0; j < half; ++j) {
                        uint32_t u = a[i + j];
                        uint32_t v = mont_mul_sc(a[i + j + half], tws[j]);
                        uint32_t s = u + v;
                        uint32_t d = (u >= v) ? (u - v) : (u + P - v);
                        a[i + j] = (s >= P) ? (s - P) : s;
                        a[i + j + half] = d;
                    }
                }
            }
        }

#if defined(__AVX2__) && defined(__FMA__)
        struct alignas(32) AvxVec { __m256i v; };
        static inline __m256i mont_mul_avx2(__m256i a, __m256i b, __m256i vP, __m256i vPinv) {
            __m256i a_od = _mm256_srli_epi64(a, 32);
            __m256i b_od = _mm256_srli_epi64(b, 32);
            __m256i t_ev = _mm256_mul_epu32(a, b);
            __m256i t_od = _mm256_mul_epu32(a_od, b_od);
            __m256i m_ev = _mm256_mul_epu32(t_ev, vPinv);
            __m256i m_od = _mm256_mul_epu32(t_od, vPinv);
            __m256i u_ev = _mm256_srli_epi64(_mm256_add_epi64(t_ev, _mm256_mul_epu32(m_ev, vP)), 32);
            __m256i u_od = _mm256_add_epi64(t_od, _mm256_mul_epu32(m_od, vP));
            __m256i res  = _mm256_blend_epi32(u_ev, u_od, 0xAA);
            return _mm256_min_epu32(res, _mm256_sub_epi32(res, vP));
        }

        void transform_8wide_avx2(AvxVec* a, bool inv) const {
            for (size_t i = 0; i < n; ++i) {
                if (i < rev[i]) std::swap(a[i].v, a[rev[i]].v);
            }
            const __m256i vP = _mm256_set1_epi32((int32_t)P);
            const __m256i vPinv = _mm256_set1_epi32((int32_t)pinv);
            const uint32_t* tw = inv ? tw_inv.data() : tw_fwd.data();
            for (size_t half = 1; half < n; half <<= 1) {
                size_t len = half << 1;
                const uint32_t* tws = tw + half;
                for (size_t i = 0; i < n; i += len) {
                    for (size_t j = 0; j < half; ++j) {
                        __m256i u = a[i + j].v;
                        __m256i v = mont_mul_avx2(a[i + j + half].v, _mm256_set1_epi32((int32_t)tws[j]), vP, vPinv);
                        __m256i sum = _mm256_add_epi32(u, v);
                        __m256i dif = _mm256_sub_epi32(u, v);
                        a[i + j].v        = _mm256_min_epu32(sum, _mm256_sub_epi32(sum, vP));
                        a[i + j + half].v = _mm256_min_epu32(dif, _mm256_add_epi32(dif, vP));
                    }
                }
            }
        }
#endif
    };

    std::vector<uint32_t> f1_fast_tab;

    void build_f1_fast_ntt(uint64_t halfM, unsigned nth, double& setup_s) {
        auto t_start = std::chrono::steady_clock::now();
        const uint32_t N = (uint32_t)N_COND;
        const uint32_t p_modN = p % N;

        // Step 1: Build H_by_r[(r - 1) * N + z] once across r = 1..p-1
        std::vector<int16_t> H_by_r((size_t)(p - 1) * N, 0);
        std::atomic<uint32_t> next_r{1};
        std::atomic<int32_t> max_H_atom{0};
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nth; ++t) {
            pool.emplace_back([&]() {
                struct Step { uint32_t pk, sp, qk, sq; };
                std::vector<Step> steps(128);
                std::vector<int32_t> row_zp(N);
                int32_t loc_max = 0;
                while (true) {
                    uint32_t r0 = next_r.fetch_add(64, std::memory_order_relaxed);
                    if (r0 >= p) break;
                    uint32_t r1 = std::min(p, r0 + 64);
                    for (uint32_t r = r0; r < r1; ++r) {
                        uint32_t x = p, y = p - r;
                        uint32_t pm2 = 1, pm1 = 0, qm2 = 0, qm1 = 1;
                        bool sgn = true;
                        uint32_t ns = 0;
                        while (y != 0) {
                            uint32_t a = x / y, rem = x % y;
                            uint32_t aN = (a < N) ? a : (a % N);
                            uint32_t pk = (aN * pm1 + pm2) % N;
                            uint32_t qk = (aN * qm1 + qm2) % N;
                            uint32_t sp = sgn ? pm1 : (pm1 == 0 ? 0 : N - pm1);
                            uint32_t sq = sgn ? qm1 : (qm1 == 0 ? 0 : N - qm1);
                            steps[ns++] = {pk, sp, qk, sq};
                            x = y; y = rem; pm2 = pm1; pm1 = pk; qm2 = qm1; qm1 = qk; sgn = !sgn;
                        }
                        std::fill(row_zp.begin(), row_zp.end(), 0);
                        for (uint32_t s_i = 0; s_i < ns; ++s_i) {
                            const Step& st = steps[s_i];
                            uint32_t c = (p_modN * st.pk) % N;
                            uint32_t d = (p_modN * st.sp) % N;
                            for (uint32_t zp = 0; zp < N; ++zp) {
                                row_zp[zp] += TN_FLAT[(size_t)c * N + d];
                                c += st.qk; if (c >= N) c -= N;
                                d += st.sq; if (d >= N) d -= N;
                            }
                        }
                        int16_t* dst = &H_by_r[(size_t)(r - 1) * N];
                        const int16_t* pN_row = &TN_FLAT[(size_t)p_modN * N];
                        for (uint32_t zp = 0; zp < N; ++zp) {
                            uint32_t z = zp + p_modN; if (z >= N) z -= N;
                            int32_t v = row_zp[zp] - pN_row[zp];
                            if (v > loc_max) loc_max = v;
                            if (-v > loc_max) loc_max = -v;
                            dst[z] = (int16_t)v;
                        }
                    }
                }
                int32_t cur = max_H_atom.load(std::memory_order_relaxed);
                while (loc_max > cur && !max_H_atom.compare_exchange_weak(cur, loc_max)) {}
            });
        }
        for (auto& th : pool) th.join();

        const int32_t max_H = max_H_atom.load();
        if (max_H >= 32000) {
            std::fprintf(stderr, "FATAL: H_by_r exceeds int16 bound (%d)!\n", max_H);
            std::abort();
        }
        static constexpr uint32_t P1 = 998244353U;
        static constexpr uint32_t P2 = 1004535809U;
        const unsigned __int128 M_crt = (unsigned __int128)P1 * P2;
        if ((unsigned __int128)max_H * p * p >= M_crt / 4) {
            std::fprintf(stderr, "FATAL: NTT product exceeds CRT range!\n");
            std::abort();
        }

        size_t L = 1;
        while (L < (size_t)(2 * p - 1)) L <<= 1;
        if (L < 8) L = 8;
        size_t K = 1;
        while (K < (size_t)(2 * N)) K <<= 1;

        NTTPlan planL, planK;
        std::vector<uint32_t> A_hat((size_t)N * L);
        std::vector<uint32_t> H_hat((size_t)N * L);
        std::vector<uint32_t> res_p1(halfM + 1, 0);
        f1_fast_tab.assign(halfM + 1, 0);

        const uint64_t invP1_mod_P2 = mod_pow_u128(P1 % P2, P2 - 2, P2);
        const uint64_t S0_sym = [&]() {
            int64_t acc = 0;
            for (uint32_t a = 1; a < p; ++a) acc += (int64_t)a * cf_eval_coprime_u64(a, p);
            return mod_p(acc);
        }();

        auto run_one_prime = [&](int pass_idx, uint32_t P) {
            planL.init(L, P, 3U);
            planK.init(K, P, 3U);
            std::fill(A_hat.begin(), A_hat.end(), 0U);
            std::fill(H_hat.begin(), H_hat.end(), 0U);

            for (uint32_t u = 1; u < p; ++u) {
                uint32_t umN = u % N;
                uint32_t x = (umN == 0) ? 0 : (N - umN);
                size_t y = L - u;
                A_hat[(size_t)x * L + y] = inv_p_tab[u] % P;
            }
            {
                std::atomic<uint32_t> cur_w{0};
                pool.clear();
                for (unsigned t = 0; t < nth; ++t) {
                    pool.emplace_back([&]() {
                        while (true) {
                            uint32_t w = cur_w.fetch_add(1, std::memory_order_relaxed);
                            if (w >= N) break;
                            uint32_t* dst = &H_hat[(size_t)w * L];
                            uint32_t w2 = (w >= p_modN) ? (w - p_modN) : (w + N - p_modN);
                            for (uint32_t r = 1; r < p; ++r) {
                                int32_t v1 = H_by_r[(size_t)(r - 1) * N + w];
                                int32_t v2 = H_by_r[(size_t)(r - 1) * N + w2];
                                dst[r]     = (v1 >= 0) ? (uint32_t)v1 : (uint32_t)(v1 + (int32_t)P);
                                dst[p + r] = (v2 >= 0) ? (uint32_t)v2 : (uint32_t)(v2 + (int32_t)P);
                            }
                        }
                    });
                }
                for (auto& th : pool) th.join();
            }

            auto do_row_ntts = [&](std::vector<uint32_t>& mat) {
                std::atomic<uint32_t> cur_row{0};
                pool.clear();
                for (unsigned t = 0; t < nth; ++t) {
                    pool.emplace_back([&]() {
#if defined(__AVX2__) && defined(__FMA__)
                        std::vector<NTTPlan::AvxVec> buf(L);
                        while (true) {
                            uint32_t r0 = cur_row.fetch_add(8, std::memory_order_relaxed);
                            if (r0 >= N) break;
                            uint32_t r1 = std::min(N, r0 + 8);
                            for (size_t f = 0; f < L; ++f) {
                                alignas(32) uint32_t tmp[8] = {0};
                                for (uint32_t rr = r0; rr < r1; ++rr) tmp[rr - r0] = mat[(size_t)rr * L + f];
                                buf[f].v = _mm256_load_si256((const __m256i*)tmp);
                            }
                            planL.transform_8wide_avx2(buf.data(), false);
                            for (size_t f = 0; f < L; ++f) {
                                alignas(32) uint32_t tmp[8];
                                _mm256_store_si256((__m256i*)tmp, buf[f].v);
                                for (uint32_t rr = r0; rr < r1; ++rr) mat[(size_t)rr * L + f] = tmp[rr - r0];
                            }
                        }
#else
                        while (true) {
                            uint32_t r0 = cur_row.fetch_add(1, std::memory_order_relaxed);
                            if (r0 >= N) break;
                            planL.transform_scalar(&mat[(size_t)r0 * L], false);
                        }
#endif
                    });
                }
                for (auto& th : pool) th.join();
            };

            do_row_ntts(A_hat);
            do_row_ntts(H_hat);

            const uint64_t invK = mod_pow_u128(K, P - 2, P);
            const uint64_t invL = mod_pow_u128(L, P - 2, P);
            const uint64_t invKL = invK * invL % P;
            const uint64_t R2 = ((unsigned __int128)1ULL << 64) % P;
            const uint32_t scale_R2 = (uint32_t)((unsigned __int128)invKL * R2 % P);

            {
                std::atomic<size_t> cur_f{0};
                pool.clear();
                for (unsigned t = 0; t < nth; ++t) {
                    pool.emplace_back([&]() {
#if defined(__AVX2__) && defined(__FMA__)
                        std::vector<NTTPlan::AvxVec> va(K), vh(K);
                        const __m256i vP = _mm256_set1_epi32((int32_t)P);
                        const __m256i vPinv = _mm256_set1_epi32((int32_t)planK.pinv);
                        const __m256i vSc = _mm256_set1_epi32((int32_t)scale_R2);
                        while (true) {
                            size_t f0 = cur_f.fetch_add(8, std::memory_order_relaxed);
                            if (f0 >= L) break;
                            for (uint32_t w = 0; w < N; ++w) {
                                va[w].v = _mm256_loadu_si256((const __m256i*)&A_hat[(size_t)w * L + f0]);
                                __m256i hv = _mm256_loadu_si256((const __m256i*)&H_hat[(size_t)w * L + f0]);
                                vh[w].v = hv;
                                vh[w + N].v = hv;
                            }
                            const __m256i z = _mm256_setzero_si256();
                            for (size_t k = N; k < K; ++k) va[k].v = z;
                            for (size_t k = 2 * N; k < K; ++k) vh[k].v = z;
                            planK.transform_8wide_avx2(va.data(), false);
                            planK.transform_8wide_avx2(vh.data(), false);
                            for (size_t k = 0; k < K; ++k) {
                                vh[k].v = NTTPlan::mont_mul_avx2(va[k].v, vh[k].v, vP, vPinv);
                            }
                            planK.transform_8wide_avx2(vh.data(), true);
                            for (uint32_t w = 0; w < N; ++w) {
                                __m256i outv = NTTPlan::mont_mul_avx2(vh[N + w].v, vSc, vP, vPinv);
                                _mm256_storeu_si256((__m256i*)&H_hat[(size_t)w * L + f0], outv);
                            }
                        }
#else
                        std::vector<uint32_t> va(K), vh(K);
                        while (true) {
                            size_t f0 = cur_f.fetch_add(1, std::memory_order_relaxed);
                            if (f0 >= L) break;
                            std::fill(va.begin(), va.end(), 0U);
                            std::fill(vh.begin(), vh.end(), 0U);
                            for (uint32_t w = 0; w < N; ++w) {
                                va[w] = A_hat[(size_t)w * L + f0];
                                uint32_t hv = H_hat[(size_t)w * L + f0];
                                vh[w] = hv;
                                vh[w + N] = hv;
                            }
                            planK.transform_scalar(va.data(), false);
                            planK.transform_scalar(vh.data(), false);
                            for (size_t k = 0; k < K; ++k) vh[k] = (uint32_t)((uint64_t)va[k] * vh[k] % P);
                            planK.transform_scalar(vh.data(), true);
                            for (uint32_t w = 0; w < N; ++w) {
                                H_hat[(size_t)w * L + f0] = (uint32_t)((uint64_t)vh[N + w] * invKL % P);
                            }
                        }
#endif
                    });
                }
                for (auto& th : pool) th.join();
            }

            {
                std::atomic<uint32_t> cur_row{0};
                pool.clear();
                for (unsigned t = 0; t < nth; ++t) {
                    pool.emplace_back([&]() {
#if defined(__AVX2__) && defined(__FMA__)
                        std::vector<NTTPlan::AvxVec> buf(L);
                        while (true) {
                            uint32_t r0 = cur_row.fetch_add(8, std::memory_order_relaxed);
                            if (r0 >= N) break;
                            uint32_t r1 = std::min(N, r0 + 8);
                            for (size_t f = 0; f < L; ++f) {
                                alignas(32) uint32_t tmp[8] = {0};
                                for (uint32_t rr = r0; rr < r1; ++rr) tmp[rr - r0] = H_hat[(size_t)rr * L + f];
                                buf[f].v = _mm256_load_si256((const __m256i*)tmp);
                            }
                            planL.transform_8wide_avx2(buf.data(), true);
                            for (size_t f = 0; f < L; ++f) {
                                alignas(32) uint32_t tmp[8];
                                _mm256_store_si256((__m256i*)tmp, buf[f].v);
                                for (uint32_t rr = r0; rr < r1; ++rr) H_hat[(size_t)rr * L + f] = tmp[rr - r0];
                            }
                        }
#else
                        while (true) {
                            uint32_t r0 = cur_row.fetch_add(1, std::memory_order_relaxed);
                            if (r0 >= N) break;
                            planL.transform_scalar(&H_hat[(size_t)r0 * L], true);
                        }
#endif
                    });
                }
                for (auto& th : pool) th.join();
            }

            std::atomic<uint64_t> next_D{1};
            pool.clear();
            for (unsigned t = 0; t < nth; ++t) {
                pool.emplace_back([&]() {
                    while (true) {
                        uint64_t d0 = next_D.fetch_add(4096, std::memory_order_relaxed);
                        if (d0 > halfM) break;
                        uint64_t d1 = std::min(halfM + 1, d0 + 4096);
                        for (uint64_t D_abs = d0; D_abs < d1; ++D_abs) {
                            uint32_t Q = (uint32_t)(D_abs / p);
                            uint32_t R = (uint32_t)(D_abs - (uint64_t)Q * p);
                            uint32_t qpN = (uint32_t)(((uint64_t)Q * p_modN) % N);
                            uint32_t w_Q = (qpN == 0) ? 0 : (N - qpN);
                            uint32_t val = H_hat[(size_t)w_Q * L + R];
                            if (pass_idx == 0) {
                                res_p1[D_abs] = val;
                            } else {
                                uint32_t v1 = res_p1[D_abs];
                                uint32_t v2 = val;
                                uint64_t diff2 = (v2 + P2 - (v1 % P2)) % P2;
                                uint64_t k = diff2 * invP1_mod_P2 % P2;
                                unsigned __int128 exact_u = (unsigned __int128)v1 + (unsigned __int128)k * P1;
                                __int128 exact = (exact_u >= M_crt / 2) ? ((__int128)exact_u - (__int128)M_crt) : (__int128)exact_u;
                                int64_t rem_p = (int64_t)(exact % (__int128)p);
                                if (rem_p < 0) rem_p += p;
                                int64_t acc = rem_p + (int64_t)S0_sym;
                                if (R != 0) {
                                    uint32_t a_bad = p - inv_p_tab[R];
                                    uint64_t num_div_p = (1ULL + (uint64_t)a_bad * D_abs) / p;
                                    int32_t s_bad = (num_div_p == D_abs) ? 0 : cf_eval_coprime_u64(num_div_p, D_abs);
                                    int32_t s_ap  = cf_eval_coprime_u64(a_bad, p);
                                    acc += (int64_t)a_bad * ((int64_t)s_bad - (int64_t)s_ap);
                                }
                                uint32_t f1 = (uint64_t)mod_p(acc) * inv2_p % p * ainv_p % p;
                                f1_fast_tab[D_abs] = f1;
                            }
                        }
                    }
                });
            }
            for (auto& th : pool) th.join();
        };

        run_one_prime(0, P1);
        run_one_prime(1, P2);
        setup_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    }

    Solver(uint32_t prime_p, int32_t trace_ap) : p(prime_p), ap(trace_ap) {
        p2 = (uint64_t)p * p;
        p3 = p2 * p;
        inv_p_tab.assign(p, 0);
        for (uint32_t i = 1; i < p; ++i) inv_p_tab[i] = (uint32_t)mod_pow_u128(i, p - 2, p);
        alpha_p = mod_p(ap);
        ainv_p = inv_p_tab[alpha_p];
        uint64_t ap_mod_p2 = mod_p2(ap);
        uint64_t ap_inv_p2 = mod_pow_u128(ap_mod_p2, (uint64_t)p * (p - 1) - 1ULL, p2);
        uint64_t corr = (unsigned __int128)p * ap_inv_p2 % p2;
        alpha_p2 = (ap_mod_p2 >= corr) ? (ap_mod_p2 - corr) : (ap_mod_p2 + p2 - corr);
        ainv_p2 = mod_pow_u128(alpha_p2, (uint64_t)p * (p - 1) - 1ULL, p2);
        inv2_p = (p + 1) / 2;
        inv2_p2 = (p2 + 1) / 2;
        nC = (uint32_t)(N_COND + 1) * (p + 1);
    }

    int run_and_verify_ex(uint64_t expected_c2_mod_p2, int ntt_mode = 0, double max_secs = 0.0) {
        auto t0 = std::chrono::steady_clock::now();
        const int64_t M = (int64_t)N_COND * p;
        const int64_t halfM = (M - 1) / 2;
        unsigned nth = std::max(1u, std::thread::hardware_concurrency());

        reps.resize(nC);
        int64_t invN_mod_p = inv_p_tab[N_COND % p];
        int64_t invp_mod_N = INV_N[p % N_COND];
        const int64_t crt_N = (int64_t)p * invp_mod_N;
        const int64_t crt_p = (int64_t)N_COND * invN_mod_p;

        for (uint32_t iN = 0; iN <= (uint32_t)N_COND; ++iN) {
            for (uint32_t ip = 0; ip <= p; ++ip) {
                uint32_t idx = iN * (p + 1) + ip;
                if (iN < (uint32_t)N_COND && ip < p) {
                    int64_t D = ((int64_t)iN * crt_N + (int64_t)ip * crt_p) % M;
                    if (D > halfM) D -= M;
                    reps[idx] = {0, -1, 1, (int32_t)D};
                } else {
                    int64_t cN = (iN == (uint32_t)N_COND) ? 0 : 1;
                    int64_t dN = (iN == (uint32_t)N_COND) ? 1 : iN;
                    int64_t cp = (ip == p) ? 0 : 1;
                    int64_t dp = (ip == p) ? 1 : ip;
                    int64_t C = (cN * crt_N + cp * crt_p) % M;
                    int64_t D = (dN * crt_N + dp * crt_p) % M;
                    if (C == 0) C = M;
                    while (std::gcd(std::abs(C), std::abs(D)) != 1) C += M;
                    int64_t u, v;
                    ext_gcd(D, -C, u, v);
                    reps[idx] = {(int32_t)u, (int32_t)v, (int32_t)C, (int32_t)D};
                }
            }
        }

        std::vector<uint64_t> m01_tab;
        uint32_t nS = 0;
        const uint32_t M01_MAGIC = 0x4D303143u;
        bool use_m01_ckpt = (p >= 10000);
        std::string m01_ckpt_path = "checkpoints/ps_m01_" + std::to_string(N_COND) + "_" + std::to_string(p) + ".bin";
        bool m01_loaded = false;
        if (use_m01_ckpt) {
            if (FILE* fp = std::fopen(m01_ckpt_path.c_str(), "rb")) {
                struct M01Hdr { uint32_t magic, N, p, nC, nS; } h{};
                if (std::fread(&h, sizeof(h), 1, fp) == 1 &&
                    h.magic == M01_MAGIC && h.N == (uint32_t)N_COND && h.p == p && h.nC == nC) {
                    m01_tab.resize(nC);
                    if (std::fread(m01_tab.data(), sizeof(uint64_t), nC, fp) == nC) {
                        nS = h.nS;
                        m01_loaded = true;
                        std::printf("[N=%d, p=%u] Fast Pass-1 m01_tab cache loaded in %.2f s (nC=%u, nS=%u)\n",
                                    N_COND, p, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(), nC, nS);
                        std::fflush(stdout);
                    }
                }
                std::fclose(fp);
            }
        }

        if (!m01_loaded) {
            bool use_ntt = (ntt_mode == 1) || (ntt_mode == 0 && SYM_FOLDED && p >= 256 && N_COND <= 1024);
            if (use_ntt && (!SYM_FOLDED || N_COND > 1024)) use_ntt = false;
            double ntt_dt = 0.0;
            if (use_ntt) {
                build_f1_fast_ntt((uint64_t)halfM, nth, ntt_dt);
                if (p >= 1000) {
                    std::printf("[N=%d, p=%u] 2D-NTT Pass-1 oracle ready in %.2f s (halfM=%lld)\n",
                                N_COND, p, ntt_dt, (long long)halfM);
                    std::fflush(stdout);
                }
            }
            m0_tab.resize(nC);
            std::atomic<uint32_t> cur{0};
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nth; ++t) {
            pool.emplace_back([&]() {
                while (true) {
                    uint32_t s = cur.fetch_add(2048, std::memory_order_relaxed);
                    if (s >= nC) break;
                    uint32_t e = std::min(nC, s + 2048);
                    for (uint32_t i = s; i < e; ++i) {
                        const CosetRep& R = reps[i];
                        uint32_t vs = (R.D == 0) ? 0 : phi_a_mod_p(R.B, R.D);
                        uint32_t vr = (R.C == 0) ? 0 : phi_a_mod_p(R.A, R.C);
                        m0_tab[i] = (vs >= vr) ? (vs - vr) : (vs + p - vr);
                    }
                }
            });
        }
        for (auto& th : pool) th.join();

        std::vector<uint32_t> uf_parent(nC), uf_mul(nC, 1), uf_add(nC, 0), uf_fval(nC, 0);
        std::vector<uint8_t> uf_fixed(nC, 0);
        for (uint32_t i = 0; i < nC; ++i) uf_parent[i] = i;

        auto uf_find = [&](auto& self, uint32_t i) -> uint32_t {
            if (uf_parent[i] == i) return i;
            uint32_t par = uf_parent[i];
            uint32_t r = self(self, par);
            if (par != r) {
                uf_add[i] = (uint32_t)(((uint64_t)uf_mul[i] * uf_add[par] + uf_add[i]) % p);
                uf_mul[i] = (uint32_t)((uint64_t)uf_mul[i] * uf_mul[par] % p);
                uf_parent[i] = r;
            }
            return r;
        };

        auto add_eq2 = [&](uint32_t i, uint32_t j, uint32_t k, uint32_t c) {
            uint32_t ri = uf_find(uf_find, i);
            uint32_t rj = uf_find(uf_find, j);
            uint32_t ai = uf_mul[i];
            uint32_t aj = (uint64_t)k * uf_mul[j] % p;
            uint32_t cst = (uf_add[i] + (uint64_t)k * uf_add[j] + c) % p;
            if (ri == rj) {
                uint32_t coef = (ai + aj) % p;
                if (coef != 0) {
                    uint32_t val = (cst == 0) ? 0 : (uint32_t)((uint64_t)(p - cst) * inv_p_tab[coef] % p);
                    uf_fixed[ri] = 1;
                    uf_fval[ri] = val;
                }
                return;
            }
            uint32_t inv_ai = inv_p_tab[ai];
            uint32_t m = (aj == 0) ? 0 : (uint32_t)((uint64_t)(p - aj) * inv_ai % p);
            uint32_t b = (cst == 0) ? 0 : (uint32_t)((uint64_t)(p - cst) * inv_ai % p);
            uf_parent[ri] = rj;
            uf_mul[ri] = m;
            uf_add[ri] = b;
            if (uf_fixed[ri] && !uf_fixed[rj]) {
                uint32_t diff = (uf_fval[ri] >= b) ? (uf_fval[ri] - b) : (uf_fval[ri] + p - b);
                uf_fixed[rj] = 1;
                uf_fval[rj] = (uint32_t)((uint64_t)diff * inv_p_tab[m] % p);
            }
        };

        for (uint32_t i = 0; i < nC; ++i) {
            const CosetRep& R = reps[i];
            uint32_t jS, cS, kS, jI, cI, kI;
            decompose_m1(R.B, -R.A, R.D, -R.C, jS, cS, kS);
            add_eq2(i, jS, kS, cS);
            decompose_m1(R.A, -R.B, -R.C, R.D, jI, cI, kI);
            add_eq2(i, jI, kI, cI);
        }
        for (uint32_t i = 0; i < nC; ++i) uf_find(uf_find, i);

        struct TriEq { uint32_t r[3]; uint32_t a[3]; uint32_t b; uint8_t len; };
        std::vector<uint8_t> tri_seen(nC, 0);
        std::vector<TriEq> tris;
        tris.reserve(nC / 3);
        for (uint32_t i = 0; i < nC; ++i) {
            if (tri_seen[i]) continue;
            const CosetRep& R = reps[i];
            uint32_t j1, c1, k1, j2, c2, k2;
            decompose_m1(R.B, -R.A - R.B, R.D, -R.C - R.D, j1, c1, k1);
            decompose_m1(-R.A - R.B, R.A, -R.C - R.D, R.C, j2, c2, k2);
            tri_seen[i] = tri_seen[j1] = tri_seen[j2] = 1;
            uint32_t roots[3] = {uf_parent[i], uf_parent[j1], uf_parent[j2]};
            uint32_t coefs[3] = {
                uf_mul[i],
                (uint32_t)((uint64_t)k1 * uf_mul[j1] % p),
                (uint32_t)((uint64_t)k2 * uf_mul[j2] % p)
            };
            uint32_t cst = (uf_add[i] + c1 + (uint64_t)k1 * uf_add[j1] + c2 + (uint64_t)k2 * uf_add[j2]) % p;
            TriEq eq{}; eq.b = cst; eq.len = 0;
            for (int t = 0; t < 3; ++t) {
                if (coefs[t] == 0) continue;
                bool merged = false;
                for (int u = 0; u < eq.len; ++u) {
                    if (eq.r[u] == roots[t]) { eq.a[u] = (eq.a[u] + coefs[t]) % p; merged = true; break; }
                }
                if (!merged) { eq.r[eq.len] = roots[t]; eq.a[eq.len] = coefs[t]; eq.len++; }
            }
            TriEq clean{}; clean.b = eq.b; clean.len = 0;
            for (int u = 0; u < eq.len; ++u) {
                if (eq.a[u] != 0) { clean.r[clean.len] = eq.r[u]; clean.a[clean.len] = eq.a[u]; clean.len++; }
            }
            if (clean.len > 0) tris.push_back(clean);
        }

        uint32_t nT = (uint32_t)tris.size();
        std::vector<uint32_t> deg(nC, 0);
        for (const auto& eq : tris) for (int u = 0; u < eq.len; ++u) deg[eq.r[u]]++;
        std::vector<uint32_t> head(nC + 1, 0);
        for (uint32_t i = 0; i < nC; ++i) head[i + 1] = head[i] + deg[i];
        std::vector<uint32_t> adj(head[nC]);
        std::fill(deg.begin(), deg.end(), 0);
        for (uint32_t ti = 0; ti < nT; ++ti) {
            for (int u = 0; u < tris[ti].len; ++u) {
                uint32_t r = tris[ti].r[u];
                adj[head[r] + deg[r]++] = ti;
            }
        }

        std::vector<uint8_t> det(nC, 0);
        for (uint32_t i = 0; i < nC; ++i) if (uf_parent[i] == i && uf_fixed[i]) det[i] = 1;
        struct ElimStep { uint32_t ti; uint32_t target_root; };
        std::vector<ElimStep> elim_stack;
        std::vector<uint8_t> tri_used(nT, 0);
        std::vector<uint32_t> q_tri;
        auto rem_undetermined = [&](uint32_t ti, uint32_t& last_r) -> int {
            int cnt = 0;
            for (int u = 0; u < tris[ti].len; ++u) {
                uint32_t r = tris[ti].r[u];
                if (!det[r]) { cnt++; last_r = r; }
            }
            return cnt;
        };
        for (uint32_t ti = 0; ti < nT; ++ti) {
            uint32_t lr = 0;
            if (rem_undetermined(ti, lr) == 1) q_tri.push_back(ti);
        }
        std::vector<uint32_t> seeds;
        uint32_t q_pos = 0;
        auto drain_queue = [&]() {
            while (q_pos < q_tri.size()) {
                uint32_t ti = q_tri[q_pos++];
                if (tri_used[ti]) continue;
                uint32_t lr = 0;
                if (rem_undetermined(ti, lr) == 1) {
                    tri_used[ti] = 1; det[lr] = 1;
                    elim_stack.push_back({ti, lr});
                    for (uint32_t pa = head[lr]; pa < head[lr + 1]; ++pa) {
                        uint32_t tj = adj[pa];
                        if (!tri_used[tj]) {
                            uint32_t lr2 = 0;
                            if (rem_undetermined(tj, lr2) == 1) q_tri.push_back(tj);
                        }
                    }
                }
            }
        };
        drain_queue();
        for (uint32_t i = 0; i < nC; ++i) {
            if (uf_parent[i] == i && !det[i]) {
                det[i] = 1; seeds.push_back(i);
                for (uint32_t pa = head[i]; pa < head[i + 1]; ++pa) {
                    uint32_t tj = adj[pa];
                    if (!tri_used[tj]) {
                        uint32_t lr2 = 0;
                        if (rem_undetermined(tj, lr2) == 1) q_tri.push_back(tj);
                    }
                }
                drain_queue();
            }
        }

        nS = (uint32_t)seeds.size();
        std::vector<int32_t> best_coset(nC, -1);
        for (uint32_t i = 0; i < nC; ++i) {
            uint32_t r = uf_parent[i];
            if (best_coset[r] < 0) best_coset[r] = (int32_t)i;
            else {
                const CosetRep& Ccur = reps[best_coset[r]];
                const CosetRep& Cnew = reps[i];
                bool cur_fast = (Ccur.A == 0 && Ccur.B == -1 && Ccur.C == 1 && Ccur.D != 0);
                bool new_fast = (Cnew.A == 0 && Cnew.B == -1 && Cnew.C == 1 && Cnew.D != 0);
                if (new_fast && (!cur_fast || std::abs(Cnew.D) < std::abs(Ccur.D))) best_coset[r] = (int32_t)i;
            }
        }

        struct CkptHeader {
            uint32_t magic;
            uint32_t N;
            uint32_t p;
            uint32_t nS;
        };
        const uint32_t CKPT_MAGIC = 0x50533032u;
        const uint32_t SENTINEL   = 0xFFFFFFFFu;
        bool use_ckpt = (!use_ntt && nS >= 500);
        std::string ckpt_path = "checkpoints/ps_seeds_" + std::to_string(N_COND) + "_" + std::to_string(p) + ".bin";

        std::vector<uint32_t> seed_vals(nS, SENTINEL);
        uint32_t preloaded = 0;
        if (use_ckpt) {
            if (FILE* fp = std::fopen(ckpt_path.c_str(), "rb")) {
                CkptHeader hdr{};
                if (std::fread(&hdr, sizeof(hdr), 1, fp) == 1 &&
                    hdr.magic == CKPT_MAGIC && hdr.N == (uint32_t)N_COND && hdr.p == p && hdr.nS == nS) {
                    if (std::fread(seed_vals.data(), sizeof(uint32_t), nS, fp) == nS) {
                        for (uint32_t s = 0; s < nS; ++s) if (seed_vals[s] != SENTINEL) ++preloaded;
                    } else {
                        std::fill(seed_vals.begin(), seed_vals.end(), SENTINEL);
                    }
                }
                std::fclose(fp);
            }
            if (p >= 10000) {
                std::printf("[N=%d, p=%u] Setup %.2f s: %u cosets -> %u seeds (%u already checkpointed)\n",
                            N_COND, p, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(),
                            nC, nS, preloaded);
                std::fflush(stdout);
            }
        }

        std::mutex ckpt_mtx;
        auto last_ckpt = std::chrono::steady_clock::now();
        auto save_ckpt = [&]() {
            if (!use_ckpt) return;
            std::string tmp_path = ckpt_path + ".tmp";
            if (FILE* fp = std::fopen(tmp_path.c_str(), "wb")) {
                CkptHeader hdr{CKPT_MAGIC, (uint32_t)N_COND, p, nS};
                std::fwrite(&hdr, sizeof(hdr), 1, fp);
                std::fwrite(seed_vals.data(), sizeof(uint32_t), nS, fp);
                std::fclose(fp);
                std::rename(tmp_path.c_str(), ckpt_path.c_str());
            }
        };

        std::atomic<uint32_t> next_s{0};
        std::atomic<uint32_t> done_s{preloaded};
        pool.clear();
        for (unsigned t = 0; t < nth; ++t) {
            pool.emplace_back([&]() {
                while (true) {
                    uint32_t b0 = next_s.fetch_add(64, std::memory_order_relaxed);
                    if (b0 >= nS) break;
                    uint32_t b1 = std::min(nS, b0 + 64);
                    uint32_t did = 0;
                    for (uint32_t s = b0; s < b1; ++s) {
                        if (seed_vals[s] != SENTINEL) continue;
                        uint32_t r = seeds[s];
                        uint32_t ci = best_coset[r];
                        uint32_t val_ci;
                        const CosetRep& R = reps[ci];
                        if (use_ntt && R.A == 0 && R.B == -1 && R.C == 1 && R.D != 0) {
                            uint64_t D_abs = (R.D > 0) ? (uint64_t)R.D : (uint64_t)(-(int64_t)R.D);
                            uint32_t f1 = f1_fast_tab[D_abs];
                            val_ci = (R.D > 0) ? ((f1 == 0) ? 0 : (p - f1)) : f1;
                        } else {
                            val_ci = direct_m1_coset(ci);
                        }
                        uint32_t diff = (val_ci >= uf_add[ci]) ? (val_ci - uf_add[ci]) : (val_ci + p - uf_add[ci]);
                        seed_vals[s] = (uint32_t)((uint64_t)diff * inv_p_tab[uf_mul[ci]] % p);
                        ++did;
                    }
                    if (did > 0 && use_ckpt) {
                        uint32_t tot_done = done_s.fetch_add(did, std::memory_order_relaxed) + did;
                        if (p >= 10000 && (tot_done & 4095u) < 64u) {
                            std::lock_guard<std::mutex> lk(ckpt_mtx);
                            auto now = std::chrono::steady_clock::now();
                            if (std::chrono::duration<double>(now - last_ckpt).count() >= 30.0) {
                                save_ckpt();
                                last_ckpt = now;
                                double dt_s = std::chrono::duration<double>(now - t0).count();
                                std::printf("  [ckpt N=%d, p=%u] %u / %u seeds (%.1f%%) at %.1f s\n",
                                            N_COND, p, tot_done, nS, 100.0 * tot_done / nS, dt_s);
                                std::fflush(stdout);
                            }
                        }
                    }
                }
            });
        }
        for (auto& th : pool) th.join();
        if (use_ckpt && preloaded < nS) save_ckpt();

        // Free NTT lookup table now that seeds are filled
        { std::vector<uint32_t>().swap(f1_fast_tab); }

        std::vector<uint32_t> root_val(nC, 0);
        for (uint32_t i = 0; i < nC; ++i) if (uf_parent[i] == i && uf_fixed[i]) root_val[i] = uf_fval[i];
        for (uint32_t s = 0; s < nS; ++s) root_val[seeds[s]] = seed_vals[s];
        for (const auto& step : elim_stack) {
            const TriEq& eq = tris[step.ti];
            uint32_t target = step.target_root, a_tgt = 0;
            uint64_t sum_other = eq.b;
            for (int u = 0; u < eq.len; ++u) {
                if (eq.r[u] == target) a_tgt = eq.a[u];
                else sum_other += (uint64_t)eq.a[u] * root_val[eq.r[u]];
            }
            sum_other %= p;
            uint32_t rhs = (sum_other == 0) ? 0 : (uint32_t)(p - sum_other);
            root_val[target] = (uint32_t)((uint64_t)rhs * inv_p_tab[a_tgt] % p);
        }

        m1_tab.resize(nC);
        for (uint32_t i = 0; i < nC; ++i) {
            uint32_t r = uf_parent[i];
            m1_tab[i] = (uint32_t)(((uint64_t)uf_mul[i] * root_val[r] + uf_add[i]) % p);
        }

        // Release large peeling buffers before Pass 2
        { std::vector<TriEq>().swap(tris); }
        { std::vector<uint32_t>().swap(adj); }
        { std::vector<uint32_t>().swap(head); }
        { std::vector<uint32_t>().swap(deg); }
        { std::vector<uint8_t>().swap(tri_used); }
        { std::vector<uint32_t>().swap(q_tri); }
        { std::vector<uint8_t>().swap(det); }
        { std::vector<ElimStep>().swap(elim_stack); }
        { std::vector<uint32_t>().swap(root_val); }
        { std::vector<uint32_t>().swap(seed_vals); }
        { std::vector<uint32_t>().swap(seeds); }
        { std::vector<int32_t>().swap(best_coset); }
        { std::vector<uint32_t>().swap(uf_parent); }
        { std::vector<uint32_t>().swap(uf_mul); }
        { std::vector<uint32_t>().swap(uf_add); }
        { std::vector<uint32_t>().swap(uf_fval); }
        { std::vector<uint8_t>().swap(uf_fixed); }

        uint32_t ncheck = std::min(100u, nC);
        uint32_t step_c = std::max(1u, nC / ncheck);
        for (uint32_t k = 0, ci = 0; k < ncheck && ci < nC; ++k, ci += step_c) {
            uint32_t sc = direct_m1_coset_scalar(ci);
            if (sc != m1_tab[ci]) {
                std::fprintf(stderr, "FATAL: coset self-check mismatch at ci=%u (scalar=%u, tab=%u)!\n", ci, sc, m1_tab[ci]);
                return false;
            }
#if defined(__AVX2__) && defined(__FMA__)
            uint32_t avx = direct_m1_coset_avx2(ci);
            if (avx != sc) {
                std::fprintf(stderr, "FATAL: AVX2 vs scalar coset self-check mismatch at ci=%u (avx=%u, scalar=%u)!\n", ci, avx, sc);
                return false;
            }
#endif
        }
        if (p >= 10000) {
            std::printf("[N=%d, p=%u] Pass-1 + 100-coset scalar self-check PASSED at %.2f s!\n",
                        N_COND, p, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
            std::fflush(stdout);
        }

        // Pack m0_tab & m1_tab into single 64-bit array to halve Pass-2 DRAM misses and apply exact Lemire fastmod
        m01_tab.resize(nC);
        for (uint32_t i = 0; i < nC; ++i) {
            m01_tab[i] = (uint64_t)m0_tab[i] | ((uint64_t)m1_tab[i] << 32);
        }
        { std::vector<uint32_t>().swap(m0_tab); }
        { std::vector<uint32_t>().swap(m1_tab); }
        { std::vector<uint32_t>().swap(f1_fast_tab); }
        if (use_m01_ckpt) {
            std::string tmp_m = m01_ckpt_path + ".tmp";
            if (FILE* fp = std::fopen(tmp_m.c_str(), "wb")) {
                struct M01Hdr { uint32_t magic, N, p, nC, nS; } h{M01_MAGIC, (uint32_t)N_COND, p, nC, nS};
                std::fwrite(&h, sizeof(h), 1, fp);
                std::fwrite(m01_tab.data(), sizeof(uint64_t), nC, fp);
                std::fclose(fp);
                std::rename(tmp_m.c_str(), m01_ckpt_path.c_str());
            }
        }
        } // end if (!m01_loaded)
        const uint32_t m1_at_0 = (uint32_t)(m01_tab[0] >> 32);
        std::vector<std::thread> pool;

        const uint32_t half_c = (p - 1) / 2;
        const uint64_t half_p_mod_p2 = (uint64_t)p * inv2_p2 % p2;
        const uint64_t one_plus_hp   = (1 + half_p_mod_p2) % p2;
        const uint64_t neg_hp        = (p2 - half_p_mod_p2) % p2;
        const uint64_t Q_p2          = p2;
        const uint32_t N             = (uint32_t)N_COND;

        const uint64_t fm_N = (uint64_t)(-1ULL) / (uint64_t)N + 1ULL;
        const uint64_t fm_p = (uint64_t)(-1ULL) / (uint64_t)p + 1ULL;
        auto fmod_N = [&](uint64_t val) -> uint32_t {
            uint64_t q = (uint64_t)(((unsigned __int128)val * fm_N) >> 64);
            return (uint32_t)(val - q * (uint64_t)N);
        };
        auto fmod_p = [&](uint64_t val) -> uint32_t {
            uint64_t q = (uint64_t)(((unsigned __int128)val * fm_p) >> 64);
            return (uint32_t)(val - q * (uint64_t)p);
        };

        std::vector<uint64_t> c_res0(half_c + 1, 0), c_res1(half_c + 1, 0), c_res2(half_c + 1, 0);
        std::vector<uint8_t> c_done(half_c + 1, 0);
        const uint32_t P2_CKPT_MAGIC = 0x50533243u;
        bool use_p2_ckpt = (p >= 10000);
        std::string p2_ckpt_path = "checkpoints/ps_pass2_" + std::to_string(N_COND) + "_" + std::to_string(p) + ".bin";
        uint32_t preloaded_c = 0;
        if (use_p2_ckpt) {
            if (FILE* fp = std::fopen(p2_ckpt_path.c_str(), "rb")) {
                struct P2Hdr { uint32_t magic, N, p, half_c; } h{};
                if (std::fread(&h, sizeof(h), 1, fp) == 1 &&
                    h.magic == P2_CKPT_MAGIC && h.N == N && h.p == p && h.half_c == half_c) {
                    if (std::fread(c_done.data(), 1, half_c + 1, fp) == half_c + 1 &&
                        std::fread(c_res0.data(), sizeof(uint64_t), half_c + 1, fp) == half_c + 1 &&
                        std::fread(c_res1.data(), sizeof(uint64_t), half_c + 1, fp) == half_c + 1 &&
                        std::fread(c_res2.data(), sizeof(uint64_t), half_c + 1, fp) == half_c + 1) {
                        for (uint32_t c = 1; c <= half_c; ++c) if (c_done[c]) ++preloaded_c;
                    } else {
                        std::fill(c_done.begin(), c_done.end(), 0);
                    }
                }
                std::fclose(fp);
            }
            if (preloaded_c > 0) {
                std::printf("[N=%d, p=%u] Pass-2 checkpoint loaded: %u / %u c-slices\n", N_COND, p, preloaded_c, half_c);
                std::fflush(stdout);
            }
        }
        auto save_p2_ckpt = [&]() {
            if (!use_p2_ckpt) return;
            std::string tmp_p = p2_ckpt_path + ".tmp";
            if (FILE* fp = std::fopen(tmp_p.c_str(), "wb")) {
                struct P2Hdr { uint32_t magic, N, p, half_c; } h{P2_CKPT_MAGIC, N, p, half_c};
                std::fwrite(&h, sizeof(h), 1, fp);
                std::fwrite(c_done.data(), 1, half_c + 1, fp);
                std::fwrite(c_res0.data(), sizeof(uint64_t), half_c + 1, fp);
                std::fwrite(c_res1.data(), sizeof(uint64_t), half_c + 1, fp);
                std::fwrite(c_res2.data(), sizeof(uint64_t), half_c + 1, fp);
                std::fclose(fp);
                std::rename(tmp_p.c_str(), p2_ckpt_path.c_str());
            }
        };

        std::atomic<uint32_t> next_c{1};
        std::atomic<uint32_t> done_c{preloaded_c};
        std::atomic<bool> stop_early{false};
        std::mutex p2_mtx;
        auto last_p2_ckpt = std::chrono::steady_clock::now();
        const int32_t base_sym2_1_0 = TN_FLAT[(size_t)N];
        const bool use_folded_tn = (SYM_FOLDED && (N & 1u) != 0u);
        const int16_t* tn_acc_ptr = use_folded_tn ? TN_FOLDED.data() : TN_FLAT.data();
        const uint32_t* inv_p_ptr = inv_p_tab.data();
        const uint16_t* inv_N_ptr = INV_N.data();
        const uint64_t* m01_ptr = m01_tab.data();
        const CosetRep* reps_ptr = reps.data();
        const uint64_t sum_b_p2 = (uint64_t)(((unsigned __int128)p * (p - 1) / 2ULL) % p2);
        const uint64_t sum_b2_p2 = (uint64_t)(((unsigned __int128)(p - 1) * p * (2ULL * p - 1) / 6ULL) % p2);
        const uint64_t sum_b3_p = (uint64_t)(((unsigned __int128)sum_b_p2 * sum_b_p2) % p);

        struct P2Slot {
            uint64_t x, y, tot_sub;
            uint64_t p_c0mul, p_k1mul;
            uint32_t pm2_p, pm1_p, qm2_p, qm1_p;
            uint32_t qm2_N, qm1_N;
            uint32_t b, p_idx, p_tn_idx;
            int32_t acc_sym2;
            bool pos_sgn, active, has_pending;
        };

        pool.clear();
        for (unsigned t = 0; t < nth; ++t) {
            pool.emplace_back([&]() {
                constexpr uint32_t K = 12;
                P2Slot slots[K];
                while (true) {
                    if (stop_early.load(std::memory_order_relaxed)) break;
                    uint32_t cs = next_c.fetch_add(4, std::memory_order_relaxed);
                    if (cs > half_c) break;
                    uint32_t ce = std::min(half_c + 1, cs + 4);
                    uint32_t did_c = 0;
                    for (uint32_t c = cs; c < ce; ++c) {
                        if (c_done[c]) continue;
                        uint64_t m0_c = phi_a_mod_p2(c, p);
                        int32_t sym2_cp = sym2_frac(c, p);
                        uint64_t sym2_cp_inv2 = (uint64_t)((unsigned __int128)mod_p2(sym2_cp) * inv2_p2 % p2);
                        uint64_t sub_cp_p2 = (unsigned __int128)sym2_cp_inv2 * ainv_p2 % p2;
                        uint64_t sub_cp_p = sub_cp_p2 % p;

                        int64_t sum_b_acc = 0;
                        __int128 sum_b2_acc = 0;
                        int64_t sum_b3_acc = 0;
                        uint64_t sum_m1_0 = 0;
                        uint64_t sum_m1_1 = 0;

                        auto init_slot = [&](P2Slot& s, uint32_t b) {
                            s.x = Q_p2;
                            s.y = (uint64_t)c + (uint64_t)b * p;
                            s.pm2_p = 1; s.pm1_p = 0;
                            s.qm2_p = 0; s.qm1_p = 1;
                            s.qm2_N = 0; s.qm1_N = 1;
                            s.pos_sgn = true;
                            s.tot_sub = m1_at_0;
                            s.acc_sym2 = base_sym2_1_0;
                            s.b = b;
                            s.active = true;
                            s.has_pending = false;
                        };

                        uint32_t next_b = 0;
                        uint32_t active_cnt = std::min(K, p);
                        for (uint32_t k = 0; k < active_cnt; ++k) {
                            init_slot(slots[k], next_b++);
                        }
                        for (uint32_t k = active_cnt; k < K; ++k) {
                            slots[k].active = false;
                            slots[k].has_pending = false;
                        }

                        while (active_cnt > 0) {
                            for (uint32_t k = 0; k < K; ++k) {
                                P2Slot& s = slots[k];
                                if (!s.active) continue;
                                if (s.has_pending) {
                                    uint64_t m01 = m01_ptr[s.p_idx];
                                    uint32_t m0v = (uint32_t)m01;
                                    uint32_t m1v = (uint32_t)(m01 >> 32);
                                    s.tot_sub += s.p_c0mul * m0v + s.p_k1mul * m1v;
                                    s.acc_sym2 += tn_acc_ptr[s.p_tn_idx];
                                    s.has_pending = false;
                                }
                                if (s.y == 0) {
                                    uint32_t r_sub = (uint32_t)(s.tot_sub % p);
                                    uint32_t m1_cb = (r_sub == 0) ? 0 : (p - r_sub);
                                    uint64_t b = s.b;
                                    uint64_t b2 = b * b;
                                    uint32_t b2_p = fmod_p(b2);
                                    uint32_t b3_p = fmod_p((uint64_t)b2_p * b);
                                    int64_t asym = (int64_t)s.acc_sym2;
                                    sum_b_acc += (int64_t)b * asym;
                                    sum_b2_acc += (__int128)b2 * asym;
                                    sum_b3_acc += (int64_t)b3_p * asym;
                                    sum_m1_0 += m1_cb;
                                    sum_m1_1 += b * m1_cb;
                                    if (next_b < p) {
                                        init_slot(s, next_b++);
                                    } else {
                                        s.active = false;
                                        --active_cnt;
                                        continue;
                                    }
                                }
                                uint64_t x = s.x, y = s.y, a, rem;
                                if (x >= (1ULL << 32)) {
                                    if (x < (y << 1)) { a = 1; rem = x - y; }
                                    else if (x < 3 * y) { a = 2; rem = x - (y << 1); }
                                    else if (x < (y << 2)) { a = 3; rem = x - 3 * y; }
                                    else { a = x / y; rem = x - a * y; }
                                } else {
                                    uint32_t x32 = (uint32_t)x, y32 = (uint32_t)y;
                                    uint64_t y64 = y32;
                                    if (x32 < (y64 << 1)) { a = 1; rem = x32 - y32; }
                                    else if (x32 < 3 * y64) { a = 2; rem = x32 - (y32 << 1); }
                                    else if (x32 < (y64 << 2)) { a = 3; rem = x32 - (uint32_t)(3 * y64); }
                                    else { a = x32 / y32; rem = x32 % y32; }
                                }
                                s.x = y;
                                s.y = rem;

                                uint32_t aN = (a < N) ? (uint32_t)a : fmod_N(a);
                                uint32_t ap_r = (a < p) ? (uint32_t)a : fmod_p(a);
                                uint32_t pk_p = fmod_p((uint64_t)ap_r * s.pm1_p + s.pm2_p);
                                uint32_t qk_p = fmod_p((uint64_t)ap_r * s.qm1_p + s.qm2_p);
                                uint32_t qk_N = fmod_N((uint64_t)aN * s.qm1_N + s.qm2_N);
                                if (use_folded_tn) {
                                    uint32_t u = (qk_N <= N - qk_N) ? qk_N : (N - qk_N);
                                    uint32_t v = (s.qm1_N <= N - s.qm1_N) ? s.qm1_N : (N - s.qm1_N);
                                    s.p_tn_idx = u * HALF_N + v;
                                } else {
                                    uint32_t dkN = s.pos_sgn ? s.qm1_N : (s.qm1_N == 0 ? 0 : N - s.qm1_N);
                                    s.p_tn_idx = qk_N * N + dkN;
                                }

                                uint32_t dN = s.pos_sgn ? s.qm1_N : (s.qm1_N == 0 ? 0 : N - s.qm1_N);
                                uint32_t dp = s.pos_sgn ? s.qm1_p : (s.qm1_p == 0 ? 0 : p - s.qm1_p);
                                uint32_t iN = (qk_N == 0) ? N : fmod_N((uint64_t)dN * inv_N_ptr[qk_N]);
                                uint32_t ip = (qk_p == 0) ? p : fmod_p((uint64_t)dp * inv_p_ptr[qk_p]);
                                uint32_t idx = iN * (p + 1) + ip;

                                uint32_t mB_p = s.pos_sgn ? s.pm1_p : (s.pm1_p == 0 ? 0 : p - s.pm1_p);
                                uint32_t gA, gB;
                                if (__builtin_expect(iN < N && ip < p, 1)) {
                                    gA = fmod_p((uint64_t)pk_p * ip + p - mB_p);
                                    gB = pk_p;
                                } else {
                                    const CosetRep& R = reps_ptr[idx];
                                    gA = mod_p((int64_t)pk_p * R.D - (int64_t)mB_p * R.C);
                                    gB = mod_p(-(int64_t)pk_p * R.B + (int64_t)mB_p * R.A);
                                }
                                uint32_t gA_neg = (gA == 0) ? 0 : (p - gA);
                                s.p_c0mul = (uint64_t)gA_neg * gB;
                                s.p_k1mul = (uint64_t)gA * gA;
                                s.p_idx = idx;
                                s.has_pending = true;
                                __builtin_prefetch(&m01_ptr[idx], 0, 0);

                                s.pm2_p = s.pm1_p; s.pm1_p = pk_p;
                                s.qm2_p = s.qm1_p; s.qm1_p = qk_p;
                                s.qm2_N = s.qm1_N; s.qm1_N = qk_N;
                                s.pos_sgn = !s.pos_sgn;
                            }
                        }
                        auto mod_p2_i128 = [&](__int128 v) -> uint64_t {
                            __int128 r = v % (__int128)p2;
                            if (r < 0) r += (__int128)p2;
                            return (uint64_t)r;
                        };
                        uint64_t t1_v1 = (unsigned __int128)mod_p2(sum_b_acc) * inv2_p2 % p2;
                        uint64_t t1_sub = (unsigned __int128)sub_cp_p2 * sum_b_p2 % p2;
                        uint64_t t1_m0 = (t1_v1 >= t1_sub) ? (t1_v1 - t1_sub) : (t1_v1 + p2 - t1_sub);
                        uint64_t t1_m1 = (sum_m1_0 % p) * (uint64_t)p;
                        uint64_t s1_mod = (t1_m0 + t1_m1) % p2;

                        uint64_t t2_v1 = (unsigned __int128)mod_p2_i128(sum_b2_acc) * inv2_p2 % p2;
                        uint64_t t2_sub = (unsigned __int128)sub_cp_p2 * sum_b2_p2 % p2;
                        uint64_t t2_m0 = (t2_v1 >= t2_sub) ? (t2_v1 - t2_sub) : (t2_v1 + p2 - t2_sub);
                        uint64_t t2_m1 = (2ULL * (sum_m1_1 % p) % p) * (uint64_t)p;
                        uint64_t s2_mod = (t2_m0 + t2_m1) % p2;

                        uint32_t t3_v1 = (uint32_t)((uint64_t)mod_p(sum_b3_acc) * inv2_p % p);
                        uint32_t t3_sub = (uint32_t)(sub_cp_p * sum_b3_p % p);
                        uint32_t s3_mod = (t3_v1 >= t3_sub) ? (t3_v1 - t3_sub) : (t3_v1 + p - t3_sub);

                        uint64_t m1_c = (unsigned __int128)s1_mod * ainv_p2 % p2;
                        uint64_t m2_c = (unsigned __int128)s2_mod * ainv_p2 % p2;
                        uint64_t m3_c = (uint64_t)s3_mod * ainv_p % p;

                        uint64_t wc = mod_pow_u128(mod_pow_u128(c, p2, p3), p, p3);
                        uint64_t wc_inv_p2 = mod_pow_u128(wc % p2, (uint64_t)p * (p - 1) - 1ULL, p2);
                        int64_t diff_cw = ((int64_t)c - (int64_t)wc) % (int64_t)p3;
                        if (diff_cw < 0) diff_cw += (int64_t)p3;
                        uint64_t tc = ((uint64_t)diff_cw / (uint64_t)p) % p2;
                        uint64_t w0 = (unsigned __int128)tc * wc_inv_p2 % p2;
                        uint64_t w1 = wc_inv_p2;
                        uint64_t w0_sq = (unsigned __int128)w0 * w0 % p2;
                        uint64_t w1_sq = (unsigned __int128)w1 * w1 % p2;
                        uint64_t two_w0w1 = (unsigned __int128)2 * w0 % p2 * w1 % p2;
                        uint64_t l0 = ((unsigned __int128)one_plus_hp * w0 + (unsigned __int128)neg_hp * w0_sq) % p2;
                        uint64_t l1 = ((unsigned __int128)one_plus_hp * w1 + (unsigned __int128)neg_hp * two_w0w1) % p2;
                        uint64_t l2 = (unsigned __int128)neg_hp * w1_sq % p2;
                        uint64_t l0_m1 = (l0 == 0) ? (p2 - 1) : (l0 - 1);
                        uint64_t two_l0_m1 = (2 * l0 + p2 - 1) % p2;
                        uint64_t b0 = (unsigned __int128)l0 * l0_m1 % p2 * inv2_p2 % p2;
                        uint64_t b1 = (unsigned __int128)l1 * two_l0_m1 % p2 * inv2_p2 % p2;
                        uint64_t b2 = (((unsigned __int128)l1 * l1 + (unsigned __int128)l2 * two_l0_m1) % p2) * inv2_p2 % p2;
                        uint64_t b3 = (unsigned __int128)l1 * l2 % p2;
                        c_res0[c] = (unsigned __int128)m0_c * ainv_p2 % p2;
                        c_res1[c] = (((unsigned __int128)l0 * m0_c + (unsigned __int128)l1 * m1_c + (unsigned __int128)l2 * m2_c) % p2) * ainv_p2 % p2;
                        c_res2[c] = (((unsigned __int128)b0 * m0_c + (unsigned __int128)b1 * m1_c + (unsigned __int128)b2 * m2_c + (unsigned __int128)b3 * m3_c) % p2) * ainv_p2 % p2;
                        c_done[c] = 1;
                        ++did_c;
                    }
                    if (did_c > 0 && (use_p2_ckpt || max_secs > 0.0)) {
                        uint32_t tot_c = done_c.fetch_add(did_c, std::memory_order_relaxed) + did_c;
                        if ((tot_c & 63u) < 4u) {
                            std::lock_guard<std::mutex> lk(p2_mtx);
                            auto now = std::chrono::steady_clock::now();
                            double dt_s = std::chrono::duration<double>(now - t0).count();
                            if (max_secs > 0.0 && dt_s >= max_secs) {
                                stop_early.store(true, std::memory_order_relaxed);
                            }
                            if (use_p2_ckpt && std::chrono::duration<double>(now - last_p2_ckpt).count() >= 30.0) {
                                save_p2_ckpt();
                                last_p2_ckpt = now;
                                std::printf("  [pass2 N=%d, p=%u] %u / %u c-slices (%.1f%%) at %.1f s\n",
                                            N_COND, p, tot_c, half_c, 100.0 * tot_c / half_c, dt_s);
                                std::fflush(stdout);
                            }
                        }
                    }
                }
            });
        }
        for (auto& th : pool) th.join();
        if (use_p2_ckpt && (done_c.load() < half_c || preloaded_c < half_c)) save_p2_ckpt();

        uint32_t finished_c = 0;
        for (uint32_t c = 1; c <= half_c; ++c) if (c_done[c]) ++finished_c;
        if (finished_c < half_c) {
            double dt_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::printf("  [pass2 N=%d, p=%u] Time budget exit cleanly saved at %u / %u c-slices (%.1f%%) in %.1f s\n",
                        N_COND, p, finished_c, half_c, 100.0 * finished_c / half_c, dt_s);
            std::fflush(stdout);
            return 2;
        }

        uint64_t c0 = 0, c1 = 0, c2 = 0;
        for (uint32_t c = 1; c <= half_c; ++c) {
            c0 = (c0 + 2 * c_res0[c]) % p2;
            c1 = (c1 + 2 * c_res1[c]) % p2;
            c2 = (c2 + 2 * c_res2[c]) % p2;
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        bool ok = (c0 == 0 && c1 == 0 && c2 == expected_c2_mod_p2);
        if (ok && use_m01_ckpt) {
            std::remove(m01_ckpt_path.c_str());
        }
        std::printf("[N=%4d, p=%5u, a_p=%4d] cosets=%7u -> seeds=%6u | c0=%llu, c1=%llu, c2=%8llu (= %2llu + %4llu*%u) | expected=%8llu | MATCH=%d (%.2f s)\n",
                    N_COND, p, ap, nC, nS,
                    (unsigned long long)c0, (unsigned long long)c1, (unsigned long long)c2,
                    (unsigned long long)(c2 % p), (unsigned long long)(c2 / p), p,
                    (unsigned long long)expected_c2_mod_p2, ok ? 1 : 0, dt);
        std::fflush(stdout);
        return ok ? 0 : 1;
    }

    bool run_and_verify(uint64_t expected_c2_mod_p2, int ntt_mode = 0) {
        return run_and_verify_ex(expected_c2_mod_p2, ntt_mode, 0.0) == 0;
    }
};

int main(int argc, char** argv) {
    int ntt_mode = 0;
    double max_secs = 0.0;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--ntt") == 0) ntt_mode = 1;
        if (std::strcmp(argv[i], "--no-ntt") == 0) ntt_mode = -1;
        if (std::strcmp(argv[i], "--max-secs") == 0 && i + 1 < argc) {
            max_secs = std::strtod(argv[i + 1], nullptr);
        }
    }
    if (argc >= 6 && std::strcmp(argv[1], "--prime") == 0) {
        const char* p1_path = argv[2];
        uint32_t p = (uint32_t)std::strtoul(argv[3], nullptr, 10);
        int32_t ap = (int32_t)std::strtol(argv[4], nullptr, 10);
        uint64_t expected = (uint64_t)std::strtoull(argv[5], nullptr, 10);
        load_p1_table(p1_path);
        return Solver(p, ap).run_and_verify_ex(expected, ntt_mode, max_secs);
    }

    bool fast_only = (argc >= 2 && std::strcmp(argv[1], "--fast") == 0);
    bool all_ok = true;
    std::printf("=== Generalized 1-Pass Pollack-Stevens Overconvergent Solver mod p^2 ===\n");
    load_p1_table("data/p1_433a1.txt");
    all_ok &= Solver(7,  -3).run_and_verify(20, ntt_mode);
    all_ok &= Solver(11, -4).run_and_verify(17, ntt_mode);
    all_ok &= Solver(13, -5).run_and_verify(39, ntt_mode);

    load_p1_table("data/p1_997c1.txt");
    all_ok &= Solver(5,  -2).run_and_verify(1, ntt_mode);
    all_ok &= Solver(7,  -4).run_and_verify(18, ntt_mode);
    all_ok &= Solver(37,  4).run_and_verify(666, ntt_mode);
    if (!fast_only) {
        all_ok &= Solver(811, -8).run_and_verify(637446, ntt_mode);
    }

    load_p1_table("data/p1_571b1.txt");
    all_ok &= Solver(7, -4).run_and_verify(18, ntt_mode);
    if (!fast_only) {
        all_ok &= Solver(4211, -105).run_and_verify(15509113, ntt_mode);
    }

    load_p1_table("data/p1_563a1.txt");
    all_ok &= Solver(7, -5).run_and_verify(19, ntt_mode);
    if (!fast_only) {
        all_ok &= Solver(4723, 70).run_and_verify(22117809, ntt_mode);
    }

    if (!all_ok) {
        std::fprintf(stderr, "FATAL: mismatch detected!\n");
        return 1;
    }
    std::printf("ALL %s OVERCONVERGENT MOD-p^2 EVALUATIONS MATCHED 100%%!\n",
                fast_only ? "8/8 FAST" : "11/11");
    return 0;
}
