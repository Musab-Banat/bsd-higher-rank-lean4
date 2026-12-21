// Native-Sieving Multi-Threaded Birch-Fricke & Mazur-Tate-Teitelbaum FFT Engine
// ==============================================================================
// Author: Mus'ab Banat (Independent Researcher, ORCID 0000-0001-9132-3849)
//
// Upgrades src/cpp/birch_mtt_general.cpp with:
//   1. Native C++17 a_1..a_M computation directly from Weierstrass coefficients
//      [a1, a2, a3, a4, a6] via Montgomery-accelerated Jacobian Shanks BSGS
//      (O(l^{1/4}) per prime, zero PARI temp files, bad-prime flags verified
//      against discriminant factorization).
//   2. Zero-storage sqrt(M)-split accumulation of B[r] = sum_{n==r (mod q)}
//      (a_n / n) * exp(-c*n) using 2-level exp lookup tables (zero expl calls
//      in hot loops) and std::thread parallelism.
//   3. Exact 80-bit long double Bluestein chirp-Z FFT with mod-(2q) integer
//      angle reduction, reducing DFT cost from O(q^2) to O(q log q).
//   4. Automatic exact omega_n(T) = (1 + T)^{p^{n-1}} - 1 deconvolution solving
//      m_1..m_K (mod p) to annihilate c_1..c_K (mod p^n), automatically fixing
//      r >= p cases (e.g. 19047851a1@5 with r = p = 5).
//   5. Built-in --selftest verifying 5077a1@7 (n=3), 24546a1@5 (n=3), and
//      234446a1@7 (n=3) with 100% U_p exactness and max_err < 1e-9.
//
// Usage:
//   ./bin/birch_mtt_fft --selftest
//   ./bin/birch_mtt_fft <label> <N> <rank> <wE> <disc_sgn> <Om_plus> <a1,a2,a3,a4,a6> <p> <n> [opts]
// Options:
//   --bad=p1:ap1,p2:ap2,...  Bad-prime a_p in {-1,0,1} (verified vs disc factorization)
//   --tol=1e-13              Exponential tail cutoff exp(-c*M) <= tol
//   --M=<num>                Override truncation M explicitly
//   --threads=2              Worker threads (default: 2)
//   --ap=<num>               Optional expected a_p cross-check
//   --tam=<num>              Optional finite Tamagawa product prod_{l<inf} c_l
//   --tors=<num>             Optional |E(Q)_tors| (default: 1)
//   --vreg=<num>             Optional v_p(Reg_p)
//   --regu=<num>             Optional Reg_p / p^r (mod p^{n-1})
//   --dump-an=<file>         Dump native a_1..a_M as raw int32_t array (for auditing)

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

namespace {

using ld = long double;
using cd = std::complex<ld>;

static inline ld get_pi() {
    static const ld PI = acosl(-1.0L);
    return PI;
}

// ============================================================================
// 64/128-bit Modular Arithmetic & Primality / Factorization
// ============================================================================

static int64_t mod_inv(int64_t a, int64_t m) {
    a %= m;
    if (a < 0) a += m;
    int64_t t = 0, newt = 1, r = m, newr = a;
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (r != 1) return -1;
    if (t < 0) t += m;
    return t;
}

static inline uint64_t add_mod(uint64_t a, uint64_t b, uint64_t m) {
    a += b;
    return a >= m ? a - m : a;
}

static inline uint64_t sub_mod(uint64_t a, uint64_t b, uint64_t m) {
    return a >= b ? a - b : a + m - b;
}

static inline uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * b) % m);
}

static uint64_t pow_mod(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t res = 1 % m;
    a %= m;
    while (e) {
        if (e & 1) res = mul_mod(res, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return res;
}

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int64_t norm_i128(__int128 x, uint64_t m) {
    __int128 mm = (__int128)m;
    __int128 r = x % mm;
    if (r < 0) r += mm;
    return (int64_t)r;
}

static uint64_t isqrt_u64(uint64_t n) {
    uint64_t x = (uint64_t)std::sqrt((double)n);
    while ((x + 1) > 0 && (__uint128_t)(x + 1) * (x + 1) <= n) x++;
    while ((__uint128_t)x * x > n) x--;
    return x;
}

static int jacobi_u64(uint64_t a, uint64_t m) {
    a %= m;
    int t = 1;
    while (a != 0) {
        while ((a & 1) == 0) {
            a >>= 1;
            uint64_t r = m & 7;
            if (r == 3 || r == 5) t = -t;
        }
        std::swap(a, m);
        if ((a & 3) == 3 && (m & 3) == 3) t = -t;
        a %= m;
    }
    return (m == 1) ? t : 0;
}

static bool is_prime_u64(uint64_t n) {
    if (n < 2) return false;
    static const uint64_t small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (uint64_t p : small) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (uint64_t a : small) {
        uint64_t x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static uint64_t pollard_rho_u64(uint64_t n) {
    if ((n & 1) == 0) return 2;
    if (n % 3 == 0) return 3;
    for (uint64_t c = 1; ; ++c) {
        uint64_t y = 2, r = 1, q = 1, g = 1, ys = 2, x = 2;
        auto f = [&](uint64_t v) { return add_mod(mul_mod(v, v, n), c, n); };
        while (g == 1) {
            x = y;
            for (uint64_t i = 0; i < r; ++i) y = f(y);
            uint64_t k = 0;
            while (k < r && g == 1) {
                ys = y;
                uint64_t lim = std::min<uint64_t>(128, r - k);
                for (uint64_t i = 0; i < lim; ++i) {
                    y = f(y);
                    uint64_t diff = x > y ? x - y : y - x;
                    q = mul_mod(q, diff, n);
                }
                g = gcd_u64(q, n);
                k += lim;
            }
            r <<= 1;
        }
        if (g == n) {
            do {
                ys = f(ys);
                uint64_t diff = x > ys ? x - ys : ys - x;
                g = gcd_u64(diff, n);
            } while (g == 1);
        }
        if (g < n) return g;
    }
}

static void factor_rec_u64(uint64_t n, std::vector<uint64_t>& out) {
    if (n <= 1) return;
    if (is_prime_u64(n)) { out.push_back(n); return; }
    uint64_t d = pollard_rho_u64(n);
    factor_rec_u64(d, out);
    factor_rec_u64(n / d, out);
}

static std::vector<std::pair<uint64_t, int>> factor_u64(uint64_t n) {
    std::vector<uint64_t> fs;
    static const uint64_t small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61};
    for (uint64_t p : small) {
        while (n % p == 0) {
            fs.push_back(p);
            n /= p;
        }
    }
    factor_rec_u64(n, fs);
    std::sort(fs.begin(), fs.end());
    std::vector<std::pair<uint64_t, int>> res;
    for (uint64_t p : fs) {
        if (res.empty() || res.back().first != p) res.emplace_back(p, 1);
        else res.back().second++;
    }
    return res;
}

static std::vector<uint64_t> unique_prime_factors_u128(__uint128_t n) {
    std::vector<uint64_t> res;
    for (uint64_t p = 2; p <= 100000 && (__uint128_t)p * p <= n; p += (p == 2 ? 1 : 2)) {
        if (n % p == 0) {
            res.push_back(p);
            while (n % p == 0) n /= p;
        }
    }
    if (n > 1) {
        if (n <= UINT64_MAX) {
            auto f = factor_u64((uint64_t)n);
            for (auto& kv : f) res.push_back(kv.first);
        } else {
            // Very rare huge discriminant factor: leave as warning signal (0 sentinel not used)
            std::fprintf(stderr, "WARN: discriminant cofactor > 2^64 skipped in factor check\n");
        }
    }
    return res;
}

// ============================================================================
// 32-bit Montgomery Arithmetic (for odd primes p < 2^31)
// ============================================================================

struct Mont32 {
    uint32_t p;
    uint32_t ninv; // -p^{-1} mod 2^32
    uint32_t r2;   // 2^64 mod p
    uint32_t one;  // 2^32 mod p

    explicit Mont32(uint32_t mod) : p(mod) {
        uint32_t inv = 1;
        for (int i = 0; i < 5; ++i) inv *= (uint32_t)(2U - p * inv);
        ninv = (uint32_t)(0U - inv);
        one = (uint32_t)((1ULL << 32) % p);
        r2 = (uint32_t)(((uint64_t)one * one) % p);
    }

    inline uint32_t redc(uint64_t T) const {
        uint32_t m = (uint32_t)T * ninv;
        uint32_t t = (uint32_t)((T + (uint64_t)m * p) >> 32);
        return t >= p ? t - p : t;
    }

    inline uint32_t to_mont(uint32_t x) const {
        return redc((uint64_t)x * r2);
    }

    inline uint32_t from_mont(uint32_t x) const {
        return redc((uint64_t)x);
    }

    inline uint32_t mul(uint32_t a, uint32_t b) const {
        return redc((uint64_t)a * b);
    }

    inline uint32_t sqr(uint32_t a) const {
        return redc((uint64_t)a * a);
    }

    inline uint32_t add(uint32_t a, uint32_t b) const {
        uint32_t c = a + b;
        return c >= p ? c - p : c;
    }

    inline uint32_t sub(uint32_t a, uint32_t b) const {
        return a >= b ? a - b : a + p - b;
    }

    inline uint32_t neg(uint32_t a) const {
        return a == 0 ? 0 : p - a;
    }

    inline uint32_t mul2(uint32_t a) const {
        return add(a, a);
    }

    inline uint32_t inv_mont(uint32_t a) const {
        // Compute (a/R)^{-1} * R = a^{-1} * R^2 via pow(a, p-2) in Mont
        uint32_t res = one;
        uint32_t base = a;
        uint32_t e = p - 2;
        while (e) {
            if (e & 1) res = mul(res, base);
            base = sqr(base);
            e >>= 1;
        }
        return res;
    }
};

struct JacPt {
    uint32_t X, Y, Z; // Z == 0 => point at infinity
};

static inline JacPt jac_inf() { return {0, 1, 0}; }

static inline JacPt jac_dbl(const Mont32& M, const JacPt& P, uint32_t a_mont) {
    if (P.Z == 0 || P.Y == 0) return jac_inf();
    uint32_t Y2 = M.sqr(P.Y);
    uint32_t S = M.mul2(M.mul2(M.mul(P.X, Y2))); // 4*X*Y^2
    uint32_t X2 = M.sqr(P.X);
    uint32_t Z2 = M.sqr(P.Z);
    uint32_t Z4 = M.sqr(Z2);
    uint32_t mm = M.add(M.add(X2, M.mul2(X2)), M.mul(a_mont, Z4)); // 3*X^2 + a*Z^4
    uint32_t X3 = M.sub(M.sqr(mm), M.mul2(S));
    uint32_t Y4 = M.sqr(Y2);
    uint32_t Y4_8 = M.mul2(M.mul2(M.mul2(Y4)));
    uint32_t Y3 = M.sub(M.mul(mm, M.sub(S, X3)), Y4_8);
    uint32_t Z3 = M.mul2(M.mul(P.Y, P.Z));
    return {X3, Y3, Z3};
}

static inline JacPt jac_add(const Mont32& M, const JacPt& P, const JacPt& Q, uint32_t a_mont) {
    if (P.Z == 0) return Q;
    if (Q.Z == 0) return P;
    uint32_t Z1Z1 = M.sqr(P.Z);
    uint32_t Z2Z2 = M.sqr(Q.Z);
    uint32_t U1 = M.mul(P.X, Z2Z2);
    uint32_t U2 = M.mul(Q.X, Z1Z1);
    uint32_t S1 = M.mul(P.Y, M.mul(Q.Z, Z2Z2));
    uint32_t S2 = M.mul(Q.Y, M.mul(P.Z, Z1Z1));
    if (U1 == U2) {
        if (S1 != S2) return jac_inf();
        return jac_dbl(M, P, a_mont);
    }
    uint32_t H = M.sub(U2, U1);
    uint32_t R = M.sub(S2, S1);
    uint32_t H2 = M.sqr(H);
    uint32_t H3 = M.mul(H, H2);
    uint32_t U1H2 = M.mul(U1, H2);
    uint32_t X3 = M.sub(M.sub(M.sqr(R), H3), M.mul2(U1H2));
    uint32_t Y3 = M.sub(M.mul(R, M.sub(U1H2, X3)), M.mul(S1, H3));
    uint32_t Z3 = M.mul(H, M.mul(P.Z, Q.Z));
    return {X3, Y3, Z3};
}

// Mixed addition where Q has Z == M.one (affine)
static inline JacPt jac_madd(const Mont32& M, const JacPt& P, uint32_t Qx, uint32_t Qy, uint32_t a_mont) {
    if (P.Z == 0) return {Qx, Qy, M.one};
    uint32_t Z1Z1 = M.sqr(P.Z);
    uint32_t U2 = M.mul(Qx, Z1Z1);
    uint32_t S2 = M.mul(Qy, M.mul(P.Z, Z1Z1));
    if (P.X == U2) {
        if (P.Y != S2) return jac_inf();
        return jac_dbl(M, P, a_mont);
    }
    uint32_t H = M.sub(U2, P.X);
    uint32_t R = M.sub(S2, P.Y);
    uint32_t H2 = M.sqr(H);
    uint32_t H3 = M.mul(H, H2);
    uint32_t U1H2 = M.mul(P.X, H2);
    uint32_t X3 = M.sub(M.sub(M.sqr(R), H3), M.mul2(U1H2));
    uint32_t Y3 = M.sub(M.mul(R, M.sub(U1H2, X3)), M.mul(P.Y, H3));
    uint32_t Z3 = M.mul(H, P.Z);
    return {X3, Y3, Z3};
}

static JacPt jac_mul(const Mont32& M, JacPt P, uint64_t k, uint32_t a_mont) {
    JacPt R = jac_inf();
    while (k) {
        if (k & 1) R = jac_add(M, R, P, a_mont);
        P = jac_dbl(M, P, a_mont);
        k >>= 1;
    }
    return R;
}

static bool jac_norm_one(const Mont32& M, const JacPt& P, uint32_t& x, uint32_t& y) {
    if (P.Z == 0) return false;
    uint32_t iz = M.inv_mont(P.Z);
    uint32_t iz2 = M.sqr(iz);
    x = M.mul(P.X, iz2);
    y = M.mul(P.Y, M.mul(iz2, iz));
    return true;
}

// Normalize array of Jacobian points into affine (Mont form) using 1 inversion
static void jac_batch_norm(const Mont32& M, const std::vector<JacPt>& pts,
                           std::vector<uint32_t>& ax, std::vector<uint32_t>& ay,
                           std::vector<uint32_t>& pref)
{
    size_t n = pts.size();
    ax.resize(n);
    ay.resize(n);
    pref.resize(n);
    uint32_t acc = M.one;
    for (size_t i = 0; i < n; ++i) {
        if (pts[i].Z != 0) acc = M.mul(acc, pts[i].Z);
        pref[i] = acc;
    }
    uint32_t inv_acc = M.inv_mont(acc);
    for (size_t i = n; i-- > 0; ) {
        if (pts[i].Z == 0) {
            ax[i] = 0;
            ay[i] = 0;
            continue;
        }
        uint32_t prev = (i == 0) ? M.one : pref[i - 1];
        uint32_t iz = M.mul(inv_acc, prev);
        inv_acc = M.mul(inv_acc, pts[i].Z);
        uint32_t iz2 = M.sqr(iz);
        ax[i] = M.mul(pts[i].X, iz2);
        ay[i] = M.mul(pts[i].Y, M.mul(iz2, iz));
    }
}

static uint64_t exact_order_pt(const Mont32& M, const JacPt& P, uint64_t mult, uint32_t a_mont) {
    thread_local std::vector<std::pair<uint64_t, int>> fac;
    thread_local std::vector<uint64_t> fs;
    fac.clear();
    fs.clear();
    uint64_t n = mult;
    static const uint64_t small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61};
    for (uint64_t p : small) {
        if (n % p == 0) {
            int e = 0;
            while (n % p == 0) { n /= p; e++; }
            fac.emplace_back(p, e);
        }
    }
    factor_rec_u64(n, fs);
    if (!fs.empty()) {
        std::sort(fs.begin(), fs.end());
        for (uint64_t p : fs) {
            if (fac.empty() || fac.back().first != p) fac.emplace_back(p, 1);
            else fac.back().second++;
        }
    }
    uint64_t ord = mult;
    for (auto& kv : fac) {
        uint64_t pr = kv.first;
        for (int i = 0; i < kv.second; ++i) {
            if (jac_mul(M, P, ord / pr, a_mont).Z == 0) ord /= pr;
            else break;
        }
    }
    return ord;
}

// ============================================================================
// Native Elliptic Curve Model & Exact a_p Engine
// ============================================================================

struct ECModel {
    int64_t a1 = 0, a2 = 0, a3 = 0, a4 = 0, a6 = 0;
    __int128 c4 = 0, c6 = 0, disc = 0;
    uint64_t N = 0;
    std::vector<std::pair<uint64_t, int>> bad_primes; // sorted by prime
    uint64_t max_bad_p = 0;

    void init(int64_t a1_, int64_t a2_, int64_t a3_, int64_t a4_, int64_t a6_,
              uint64_t N_, const std::vector<std::pair<uint64_t, int>>& bad_in)
    {
        a1 = a1_; a2 = a2_; a3 = a3_; a4 = a4_; a6 = a6_; N = N_;
        __int128 A1 = a1, A2 = a2, A3 = a3, A4 = a4, A6 = a6;
        __int128 b2 = A1 * A1 + 4 * A2;
        __int128 b4 = 2 * A4 + A1 * A3;
        __int128 b6 = A3 * A3 + 4 * A6;
        __int128 b8 = A1 * A1 * A6 + 4 * A2 * A6 - A1 * A3 * A4 + A2 * A3 * A3 - A4 * A4;
        c4 = b2 * b2 - 24 * b4;
        c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6;
        disc = -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6;
        if (c4 * c4 * c4 - c6 * c6 != (__int128)1728 * disc) {
            std::fprintf(stderr, "ERROR: Tate invariant identity c4^3 - c6^2 = 1728*disc failed\n");
            std::exit(2);
        }
        if (disc == 0) {
            std::fprintf(stderr, "ERROR: singular curve (disc = 0)\n");
            std::exit(2);
        }
        bad_primes = bad_in;
        std::sort(bad_primes.begin(), bad_primes.end());
        for (size_t i = 0; i < bad_primes.size(); ++i) {
            uint64_t bp = bad_primes[i].first;
            int bap = bad_primes[i].second;
            if (!is_prime_u64(bp) || (bap != -1 && bap != 0 && bap != 1)) {
                std::fprintf(stderr, "ERROR: invalid bad-prime spec %llu:%d\n",
                             (unsigned long long)bp, bap);
                std::exit(2);
            }
            __int128 ad = disc < 0 ? -disc : disc;
            if (ad % bp != 0 || N % bp != 0) {
                std::fprintf(stderr, "ERROR: --bad prime %llu does not divide both N=%llu and disc\n",
                             (unsigned long long)bp, (unsigned long long)N);
                std::exit(2);
            }
            if (bp > max_bad_p) max_bad_p = bp;
        }
        // Verify every prime factor of N is supplied in --bad, and inspect disc factors
        auto nfac = factor_u64(N);
        for (auto& kv : nfac) {
            uint64_t np = kv.first;
            if (lookup_bad(np) == 99) {
                std::fprintf(stderr, "ERROR: missing --bad flag for prime %llu | N=%llu\n",
                             (unsigned long long)np, (unsigned long long)N);
                std::exit(2);
            }
        }
        __int128 ad = disc < 0 ? -disc : disc;
        auto dfac = unique_prime_factors_u128(ad);
        for (uint64_t dp : dfac) {
            if (N % dp != 0) {
                std::fprintf(stderr, "ERROR: prime %llu divides disc but not N (non-minimal model unsupported)\n",
                             (unsigned long long)dp);
                std::exit(2);
            }
        }
    }

    inline int lookup_bad(uint64_t l) const {
        if (l > max_bad_p) return 99;
        for (const auto& kv : bad_primes) {
            if (kv.first == l) return kv.second;
            if (kv.first > l) break;
        }
        return 99;
    }

    int64_t compute_ap_small_enum(uint32_t l) const {
        int64_t A1 = ((a1 % (int64_t)l) + l) % l;
        int64_t A2 = ((a2 % (int64_t)l) + l) % l;
        int64_t A3 = ((a3 % (int64_t)l) + l) % l;
        int64_t A4 = ((a4 % (int64_t)l) + l) % l;
        int64_t A6 = ((a6 % (int64_t)l) + l) % l;
        int64_t cnt = 0;
        for (int64_t x = 0; x < (int64_t)l; ++x) {
            int64_t rhs = (((x * x + A2 * x + A4) % l) * x + A6) % l;
            if (rhs < 0) rhs += l;
            for (int64_t y = 0; y < (int64_t)l; ++y) {
                int64_t lhs = (y * y + A1 * x * y + A3 * y) % l;
                if (lhs == rhs) cnt++;
            }
        }
        return (int64_t)l - cnt;
    }

    int64_t compute_ap_bsgs(uint32_t l, uint32_t A, uint32_t B) const {
        Mont32 M(l);
        uint32_t Am = M.to_mont(A);
        uint32_t Bm = M.to_mont(B);
        int64_t H = (int64_t)isqrt_u64(4ULL * l); // |a_l| <= H
        int64_t m = (int64_t)isqrt_u64((uint64_t)H) + 1;
        int64_t S = 2 * m + 1;
        int64_t G_max = (H + m) / S + 1;

        // Reuse thread-local scratch buffers to eliminate per-prime heap allocations
        struct BSGSScratch {
            std::vector<uint32_t> hkey;
            std::vector<int32_t> hval;
            std::vector<JacPt> baby, gpts;
            std::vector<uint32_t> bx, by, pref, gx, gy;
            std::vector<int64_t> gk, hits, cands, next_cands;
        };
        thread_local BSGSScratch sc;

        size_t hsz = 64;
        while (hsz < (size_t)(4 * (m + 2))) hsz <<= 1;
        size_t hmask = hsz - 1;
        if (sc.hkey.size() < hsz) { sc.hkey.resize(hsz); sc.hval.resize(hsz); }

        // CRT state for rare small-order fallback
        bool have_crt = false;
        int64_t cur_mod = 1;
        int64_t cur_rem = 0;
        sc.cands.clear();

        for (uint32_t x0 = 1; x0 < l; ++x0) {
            uint64_t x0m = x0;
            uint64_t fx = ((mul_mod(x0m, x0m, l) + A) % l * x0m + B) % l;
            if (fx == 0) continue;
            int sign_tw = jacobi_u64(fx, l); // +1 => E_d has order l+1-a_l; -1 => l+1+a_l
            if (sign_tw == 0) continue;

            // Twist E_d: Y^2 = X^3 + A*d^2*X + B*d^3, point P = (d*x0, d^2, 1)
            uint32_t dm = M.to_mont((uint32_t)fx);
            uint32_t d2m = M.sqr(dm);
            uint32_t ad = M.mul(Am, d2m);
            uint32_t Px = M.mul(dm, M.to_mont(x0));
            uint32_t Py = d2m;
            JacPt P = {Px, Py, M.one};

            // Fast path: if we already have a congruence cur_rem (mod cur_mod)
            if (have_crt) {
                sc.next_cands.clear();
                if (!sc.cands.empty()) {
                    for (int64_t t : sc.cands) {
                        uint64_t ord_cand = (uint64_t)((int64_t)l + 1 - (int64_t)sign_tw * t);
                        if (jac_mul(M, P, ord_cand, ad).Z == 0) sc.next_cands.push_back(t);
                    }
                } else {
                    int64_t start = -H;
                    int64_t r = ((start % cur_mod) + cur_mod) % cur_mod;
                    int64_t diff = cur_rem - r;
                    if (diff < 0) diff += cur_mod;
                    for (int64_t t = start + diff; t <= H; t += cur_mod) {
                        uint64_t ord_cand = (uint64_t)((int64_t)l + 1 - (int64_t)sign_tw * t);
                        if (jac_mul(M, P, ord_cand, ad).Z == 0) sc.next_cands.push_back(t);
                    }
                }
                if (sc.next_cands.size() == 1) return sc.next_cands[0];
                if (sc.next_cands.size() > 1) {
                    uint64_t g_ord = (uint64_t)((int64_t)l + 1 - (int64_t)sign_tw * sc.next_cands[0]);
                    uint64_t op = exact_order_pt(M, P, g_ord, ad);
                    int64_t t0 = sc.next_cands[0];
                    sc.cands.swap(sc.next_cands);
                    if (op > (uint64_t)(2 * H)) return sc.cands[0];
                    cur_mod = (int64_t)(op / gcd_u64((uint64_t)cur_mod, op) * (uint64_t)cur_mod);
                    cur_rem = ((t0 % cur_mod) + cur_mod) % cur_mod;
                    continue;
                }
                std::fprintf(stderr, "ERROR: BSGS CRT inconsistency at l=%u\n", l);
                std::exit(2);
            }

            // Baby steps: 0, 1*P, ..., m*P
            sc.baby.clear();
            sc.baby.push_back(jac_inf());
            sc.baby.push_back(P);
            bool small_baby = false;
            for (int64_t j = 2; j <= m; ++j) {
                JacPt nxt = jac_madd(M, sc.baby.back(), Px, Py, ad);
                if (nxt.Z == 0) { small_baby = true; break; }
                sc.baby.push_back(nxt);
            }
            if (small_baby) continue; // ord(P) <= m, try next x0

            jac_batch_norm(M, sc.baby, sc.bx, sc.by, sc.pref);

            std::fill_n(sc.hval.data(), hsz, -1);
            bool dup_baby = false;
            for (int64_t j = 1; j <= m; ++j) {
                uint32_t key = sc.bx[(size_t)j];
                size_t idx = (key * 2654435761U) & hmask;
                while (sc.hval[idx] != -1) {
                    if (sc.hkey[idx] == key) { dup_baby = true; break; }
                    idx = (idx + 1) & hmask;
                }
                if (dup_baby) break;
                sc.hkey[idx] = key;
                sc.hval[idx] = (int32_t)j;
            }
            if (dup_baby) continue; // ord(P) <= 2*m, try next x0

            // Giant steps: Q_k = (l + 1 + k*S) * P for k = 0, +1..-1, ..., +G_max, -G_max
            JacPt step_j = jac_mul(M, P, (uint64_t)S, ad);
            uint32_t sx, sy;
            if (!jac_norm_one(M, step_j, sx, sy)) continue; // ord(P) | S, try next x0
            uint32_t neg_sy = M.neg(sy);

            JacPt Q0 = jac_mul(M, P, (uint64_t)l + 1, ad);
            sc.gpts.clear();
            sc.gk.clear();
            sc.gpts.push_back(Q0); sc.gk.push_back(0);
            JacPt Qp = Q0, Qn = Q0;
            for (int64_t k = 1; k <= G_max; ++k) {
                Qp = jac_madd(M, Qp, sx, sy, ad);
                Qn = jac_madd(M, Qn, sx, neg_sy, ad);
                sc.gpts.push_back(Qp); sc.gk.push_back(k);
                sc.gpts.push_back(Qn); sc.gk.push_back(-k);
            }
            jac_batch_norm(M, sc.gpts, sc.gx, sc.gy, sc.pref);

            sc.hits.clear();
            for (size_t i = 0; i < sc.gpts.size(); ++i) {
                int64_t k = sc.gk[i];
                if (sc.gpts[i].Z == 0) {
                    int64_t u = k * S;
                    if (u >= -H && u <= H) sc.hits.push_back(u);
                    continue;
                }
                uint32_t key = sc.gx[i];
                size_t idx = (key * 2654435761U) & hmask;
                while (sc.hval[idx] != -1) {
                    if (sc.hkey[idx] == key) {
                        int64_t j = sc.hval[idx];
                        if (sc.gy[i] == sc.by[(size_t)j]) {
                            int64_t u = k * S - j;
                            if (u >= -H && u <= H) sc.hits.push_back(u);
                        }
                        if (sc.gy[i] == M.neg(sc.by[(size_t)j])) {
                            int64_t u = k * S + j;
                            if (u >= -H && u <= H) sc.hits.push_back(u);
                        }
                        break;
                    }
                    idx = (idx + 1) & hmask;
                }
            }
            if (sc.hits.empty()) {
                std::fprintf(stderr, "ERROR: BSGS found no hit at l=%u\n", l);
                std::exit(2);
            }
            std::sort(sc.hits.begin(), sc.hits.end());
            sc.hits.erase(std::unique(sc.hits.begin(), sc.hits.end()), sc.hits.end());
            for (int64_t& h : sc.hits) h = (int64_t)sign_tw * (-h);
            std::sort(sc.hits.begin(), sc.hits.end());

            // Check exact order of P to certify uniqueness (even when H < ord(P) <= 2*H!)
            uint64_t m0 = (uint64_t)((int64_t)l + 1 - (int64_t)sign_tw * sc.hits[0]);
            uint64_t op = exact_order_pt(M, P, m0, ad);
            if (op > (uint64_t)(2 * H)) {
                return sc.hits[0];
            }
            // Otherwise switch to CRT refinement on next x0
            have_crt = true;
            cur_mod = (int64_t)op;
            cur_rem = ((sc.hits[0] % cur_mod) + cur_mod) % cur_mod;
            sc.cands.swap(sc.hits);
            (void)Bm;
        }
        std::fprintf(stderr, "ERROR: BSGS exhausted x0 at l=%u\n", l);
        std::exit(2);
    }

    int64_t compute_ap(uint32_t l) const {
        int b = lookup_bad(l);
        if (b != 99) return b;
        if (l == 2 || l == 3) return compute_ap_small_enum(l);
        uint32_t A = (uint32_t)norm_i128((__int128)-27 * c4, l);
        uint32_t B = (uint32_t)norm_i128((__int128)-54 * c6, l);
        if (l < 300) {
            int64_t s = 0;
            for (uint32_t x = 0; x < l; ++x) {
                uint64_t fx = (((uint64_t)x * x + A) % l * x + B) % l;
                if (fx != 0) s += jacobi_u64(fx, l);
            }
            return -s;
        }
        return compute_ap_bsgs(l, A, B);
    }
};

// ============================================================================
// 80-bit Long Double Bluestein Chirp-Z FFT (exact mod-(2q) integer angles)
// ============================================================================

struct FFTPlan {
    size_t L = 0;
    std::vector<size_t> bitrev;
    std::vector<std::vector<cd>> tw_fwd;
    std::vector<std::vector<cd>> tw_inv;

    explicit FFTPlan(size_t n) : L(n) {
        bitrev.assign(L, 0);
        int bits = 0;
        while ((1ULL << bits) < L) bits++;
        for (size_t i = 0; i < L; ++i) {
            size_t r = 0, x = i;
            for (int b = 0; b < bits; ++b) { r = (r << 1) | (x & 1); x >>= 1; }
            bitrev[i] = r;
        }
        const ld PI = get_pi();
        for (size_t len = 2; len <= L; len <<= 1) {
            size_t half = len >> 1;
            std::vector<cd> wf(half), wi(half);
            for (size_t j = 0; j < half; ++j) {
                ld ang = (2.0L * PI * (ld)j) / (ld)len;
                ld cs = cosl(ang), sn = sinl(ang);
                wf[j] = cd(cs, -sn);
                wi[j] = cd(cs, sn);
            }
            tw_fwd.push_back(std::move(wf));
            tw_inv.push_back(std::move(wi));
        }
    }

    void run(std::vector<cd>& a, bool inverse) const {
        for (size_t i = 0; i < L; ++i) {
            size_t j = bitrev[i];
            if (i < j) std::swap(a[i], a[j]);
        }
        size_t stage = 0;
        for (size_t len = 2; len <= L; len <<= 1, ++stage) {
            size_t half = len >> 1;
            const auto& tw = inverse ? tw_inv[stage] : tw_fwd[stage];
            for (size_t i = 0; i < L; i += len) {
                for (size_t j = 0; j < half; ++j) {
                    cd u = a[i + j];
                    cd v = a[i + j + half] * tw[j];
                    a[i + j] = u + v;
                    a[i + j + half] = u - v;
                }
            }
        }
        if (inverse) {
            ld invL = 1.0L / (ld)L;
            for (size_t i = 0; i < L; ++i) a[i] *= invL;
        }
    }
};

// Compute S[a] = sum_{j=0}^{q-1} B[j] * cos(2*pi*a*j/q) for all a in [0, q-1]
static std::vector<ld> cosine_dft_bluestein(const std::vector<ld>& B) {
    uint64_t q = B.size();
    std::vector<ld> out(q, 0.0L);
    const ld PI = get_pi();
    if (q == 1) {
        out[0] = B[0];
        return out;
    }
    if (q <= 64) {
        std::vector<ld> cosTab(q);
        for (uint64_t k = 0; k < q; ++k) cosTab[k] = cosl((2.0L * PI * (ld)k) / (ld)q);
        for (uint64_t a = 0; a < q; ++a) {
            ld s = 0.0L;
            uint64_t k = 0;
            for (uint64_t j = 0; j < q; ++j) {
                if (B[j] != 0.0L) s += B[j] * cosTab[k];
                k += a;
                if (k >= q) k -= q;
            }
            out[a] = s;
        }
        return out;
    }

    size_t L = 1;
    while (L < (size_t)(2 * q - 1)) L <<= 1;

    std::vector<cd> chirp(q);
    uint64_t q2 = 2 * q;
    for (uint64_t k = 0; k < q; ++k) {
        uint64_t t = (uint64_t)(((__uint128_t)k * k) % q2);
        ld ang = (PI * (ld)t) / (ld)q;
        chirp[k] = cd(cosl(ang), sinl(ang));
    }

    std::vector<cd> u(L, cd(0.0L, 0.0L)), v(L, cd(0.0L, 0.0L));
    for (uint64_t j = 0; j < q; ++j) u[j] = B[j] * chirp[j];
    v[0] = std::conj(chirp[0]);
    for (uint64_t d = 1; d < q; ++d) {
        cd c = std::conj(chirp[d]);
        v[d] = c;
        v[L - d] = c;
    }

    FFTPlan plan(L);
    plan.run(u, false);
    plan.run(v, false);
    for (size_t i = 0; i < L; ++i) u[i] *= v[i];
    plan.run(u, true);

    for (uint64_t a = 0; a < q; ++a) {
        out[a] = (u[a] * chirp[a]).real();
    }
    return out;
}

// ============================================================================
// Zero-Storage sqrt(M)-Split Multi-Threaded Accumulation of B[r]
// ============================================================================

struct SmallPrimeData {
    uint32_t p;
    int64_t ap;
    bool is_bad;
};

struct ExpTable {
    static constexpr uint64_t SHIFT = 12;
    static constexpr uint64_t MASK = (1ULL << SHIFT) - 1;
    std::vector<ld> lo, hi;

    ExpTable(ld c, uint64_t M) {
        lo.resize(1ULL << SHIFT);
        for (uint64_t i = 0; i < (1ULL << SHIFT); ++i) lo[i] = expl(-c * (ld)i);
        uint64_t nhi = (M >> SHIFT) + 2;
        hi.resize(nhi);
        for (uint64_t i = 0; i < nhi; ++i) hi[i] = expl(-c * (ld)(i << SHIFT));
    }

    inline ld eval(uint64_t n) const {
        return hi[n >> SHIFT] * lo[n & MASK];
    }
};

struct SmoothCtx {
    const std::vector<SmallPrimeData>* sp;
    uint64_t M;
    uint64_t q;
    const ExpTable* et;
    std::vector<ld>* B;

    void dfs(size_t start_idx, uint64_t cur_n, int64_t cur_a, ld cur_ainv) const {
        (*B)[cur_n % q] += cur_ainv * et->eval(cur_n);
        const auto& primes = *sp;
        size_t K = primes.size();
        uint64_t max_pe = M / cur_n;
        for (size_t i = start_idx; i < K; ++i) {
            uint64_t p = primes[i].p;
            if (p > max_pe) break;
            int64_t ap = primes[i].ap;
            bool bad = primes[i].is_bad;
            uint64_t pe = p;
            int64_t a_prev = 1, a_curr = ap;
            for (;;) {
                if (a_curr != 0) {
                    ld pe_ainv = (ld)a_curr / (ld)pe;
                    dfs(i + 1, cur_n * pe, cur_a * a_curr, cur_ainv * pe_ainv);
                }
                if (p > max_pe / pe) break;
                pe *= p;
                int64_t a_next = bad ? (a_curr * ap) : (ap * a_curr - (int64_t)p * a_prev);
                a_prev = a_curr;
                a_curr = a_next;
            }
        }
    }
};

struct SmallCache {
    uint64_t S = 0;
    std::vector<SmallPrimeData> small_primes;
    std::vector<int32_t> a_small;
    std::vector<ld> ainv_small;
};

static SmallCache build_small_cache(const ECModel& E, uint64_t M) {
    SmallCache sc;
    sc.S = isqrt_u64(M) + 1;
    if (sc.S < 3) sc.S = 3;
    std::vector<uint8_t> is_comp(sc.S + 1, 0);
    std::vector<int64_t> ap_cache(sc.S + 1, 0);
    std::vector<uint8_t> bad_cache(sc.S + 1, 0);
    for (uint64_t p = 2; p <= sc.S; ++p) {
        if (!is_comp[p]) {
            int64_t ap = E.compute_ap((uint32_t)p);
            bool bad = (E.lookup_bad(p) != 99);
            ap_cache[p] = ap;
            bad_cache[p] = bad ? 1 : 0;
            sc.small_primes.push_back({(uint32_t)p, ap, bad});
            for (uint64_t j = p * p; j <= sc.S; j += p) is_comp[j] = 1;
        }
    }
    // Multiplicative build of a_small[1..S] using cached a_p
    sc.a_small.assign(sc.S + 1, 0);
    sc.ainv_small.assign(sc.S + 1, 0.0L);
    std::vector<uint32_t> spf(sc.S + 1, 0);
    for (const auto& pd : sc.small_primes) {
        for (uint64_t j = pd.p; j <= sc.S; j += pd.p) {
            if (spf[j] == 0) spf[j] = pd.p;
        }
    }
    sc.a_small[1] = 1;
    sc.ainv_small[1] = 1.0L;
    for (uint64_t n = 2; n <= sc.S; ++n) {
        uint64_t p = spf[n];
        uint64_t m = n / p;
        int64_t ap = ap_cache[p];
        if (m % p != 0) {
            sc.a_small[n] = (int32_t)(sc.a_small[m] * ap);
        } else {
            uint64_t m2 = m / p;
            if (bad_cache[p]) sc.a_small[n] = (int32_t)(sc.a_small[m] * ap);
            else sc.a_small[n] = (int32_t)(ap * sc.a_small[m] - (int64_t)p * sc.a_small[m2]);
        }
        if (sc.a_small[n] != 0) sc.ainv_small[n] = (ld)sc.a_small[n] / (ld)n;
    }
    return sc;
}

static std::vector<ld> compute_B_parallel(
    const ECModel& E, const SmallCache& sc,
    uint64_t M, uint64_t N, uint64_t q, int n_threads)
{
    const ld PI = get_pi();
    const ld c = (2.0L * PI) / ((ld)q * sqrtl((ld)N));
    ExpTable et(c, M);

    if (n_threads < 1) n_threads = 1;
    if (M < 50000) n_threads = 1;

    std::vector<std::vector<ld>> B_locals((size_t)n_threads, std::vector<ld>(q, 0.0L));

    // Seed smooth tasks cleanly: n=1 + first-level p^e (guaranteed disjoint partitions)
    struct SmoothTask { size_t start_idx; uint64_t cur_n; int64_t cur_a; };
    std::vector<SmoothTask> stasks;
    B_locals[0][1 % q] += et.eval(1);
    for (size_t i = 0; i < sc.small_primes.size(); ++i) {
        uint64_t p = sc.small_primes[i].p;
        if (p > M) break;
        int64_t ap = sc.small_primes[i].ap;
        bool bad = sc.small_primes[i].is_bad;
        uint64_t pe = p;
        int64_t a_prev = 1, a_curr = ap;
        for (;;) {
            if (a_curr != 0) stasks.push_back({i + 1, pe, a_curr});
            if (p > M / pe) break;
            pe *= p;
            int64_t a_next = bad ? (a_curr * ap) : (ap * a_curr - (int64_t)p * a_prev);
            a_prev = a_curr;
            a_curr = a_next;
        }
    }
    std::atomic<size_t> next_smooth{0};

    // Segmented sieve over (S, M] for primes l > S
    uint64_t seg_start = sc.S + 1;
    if ((seg_start & 1) == 0) seg_start++;
    const uint64_t SEG = 1ULL << 18; // 262,144 numbers per segment
    uint64_t num_segs = (seg_start <= M) ? ((M - seg_start) / SEG + 1) : 0;
    std::atomic<uint64_t> next_seg{0};

    auto worker = [&](int tid) {
        auto& Bloc = B_locals[(size_t)tid];
        // Pass 1: smooth numbers P(n) <= S
        SmoothCtx sctx{&sc.small_primes, M, q, &et, &Bloc};
        for (;;) {
            size_t idx = next_smooth.fetch_add(1, std::memory_order_relaxed);
            if (idx >= stasks.size()) break;
            const auto& t = stasks[idx];
            sctx.dfs(t.start_idx, t.cur_n, t.cur_a, (ld)t.cur_a / (ld)t.cur_n);
        }
        // Pass 2: numbers n = l * m with unique prime l in (S, M]
        std::vector<uint8_t> mark;
        while (true) {
            uint64_t sid = next_seg.fetch_add(1, std::memory_order_relaxed);
            if (sid >= num_segs) break;
            uint64_t lo = seg_start + sid * SEG;
            if ((lo & 1) == 0) lo++;
            uint64_t hi = std::min(M, seg_start + (sid + 1) * SEG - 1);
            if (lo > hi) continue;
            uint64_t len = (hi - lo) / 2 + 1;
            mark.assign(len, 0);
            for (size_t i = 1; i < sc.small_primes.size(); ++i) { // skip p=2 (odds only)
                uint64_t p = sc.small_primes[i].p;
                if (p * p > hi) break;
                uint64_t first = ((lo + p - 1) / p) * p;
                if (first < p * p) first = p * p;
                if ((first & 1) == 0) first += p;
                for (uint64_t j = first; j <= hi; j += 2 * p) {
                    mark[(j - lo) >> 1] = 1;
                }
            }
            for (uint64_t idx = 0; idx < len; ++idx) {
                if (mark[idx]) continue;
                uint64_t l = lo + 2 * idx;
                int64_t al = E.compute_ap((uint32_t)l);
                if (al == 0) continue;
                ld wl = (ld)al / (ld)l;
                uint64_t lim = M / l;
                uint64_t step = l % q;
                uint64_t r = step;
                uint64_t n = l;
                if (lim == 1) {
                    Bloc[r] += wl * et.eval(n);
                } else {
                    for (uint64_t m = 1; m <= lim; ++m, n += l) {
                        ld am = sc.ainv_small[m];
                        if (am != 0.0L) Bloc[r] += (wl * am) * et.eval(n);
                        r += step;
                        if (r >= q) r -= q;
                    }
                }
            }
        }
    };

    if (n_threads == 1) {
        worker(0);
    } else {
        std::vector<std::thread> ths;
        for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker, t);
        for (auto& th : ths) th.join();
    }

    std::vector<ld> B(q, 0.0L);
    for (int t = 0; t < n_threads; ++t) {
        for (uint64_t r = 0; r < q; ++r) B[r] += B_locals[(size_t)t][r];
    }
    return B;
}

// Optional sequential dump of exact native a_1..a_M for auditing against PARI ellan
static void dump_an_native(const ECModel& E, uint64_t M, const std::string& path) {
    std::vector<int32_t> an(M, 0);
    std::vector<uint32_t> spf(M + 1, 0);
    std::vector<uint32_t> primes;
    for (uint64_t i = 2; i <= M; ++i) {
        if (spf[i] == 0) {
            spf[i] = (uint32_t)i;
            primes.push_back((uint32_t)i);
        }
        for (uint32_t p : primes) {
            if (p > spf[i] || (uint64_t)i * p > M) break;
            spf[i * p] = p;
        }
    }
    an[0] = 1;
    for (uint64_t n = 2; n <= M; ++n) {
        uint64_t p = spf[n];
        uint64_t m = n / p;
        if (n == p) {
            an[n - 1] = (int32_t)E.compute_ap((uint32_t)p);
        } else if (m % p != 0) {
            an[n - 1] = (int32_t)((int64_t)an[m - 1] * an[p - 1]);
        } else {
            uint64_t m2 = m / p;
            int64_t ap = an[p - 1];
            if (E.lookup_bad(p) != 99) an[n - 1] = (int32_t)((int64_t)an[m - 1] * ap);
            else an[n - 1] = (int32_t)(ap * an[m - 1] - (int64_t)p * an[m2 - 1]);
        }
    }
    std::ofstream ofs(path, std::ios::binary);
    ofs.write(reinterpret_cast<const char*>(an.data()), (std::streamsize)(M * sizeof(int32_t)));
}

// ============================================================================
// Level Symbols, U_p Audit, MTT, omega_n Deconvolution & Strong p-adic BSD
// ============================================================================

static std::vector<int64_t> compute_level_symbols_fft(
    const ECModel& E, const SmallCache& sc,
    uint64_t M, uint64_t N, int wE, ld scale, ld Om,
    uint64_t p, uint64_t q, int n_threads,
    ld& max_err_out, uint64_t& n_checked_out, double& t_b_out, double& t_fft_out)
{
    auto t0 = std::chrono::steady_clock::now();
    auto B = compute_B_parallel(E, sc, M, N, q, n_threads);
    auto t1 = std::chrono::steady_clock::now();
    auto S = cosine_dft_bluestein(B);
    auto t2 = std::chrono::steady_clock::now();
    t_b_out = std::chrono::duration<double>(t1 - t0).count();
    t_fft_out = std::chrono::duration<double>(t2 - t1).count();

    std::vector<int64_t> sym(q, 0);
    ld max_err = 0.0L;
    uint64_t n_checked = 0;

    if (q == 1) {
        ld val = -(scale * (1.0L + (ld)wE) * S[0]) / Om;
        int64_t iv = llroundl(val);
        max_err = fabsl(val - (ld)iv);
        sym[0] = iv;
        max_err_out = max_err;
        n_checked_out = 1;
        return sym;
    }

    uint64_t half = q / 2;
    for (uint64_t a = 1; a <= half; ++a) {
        if (a % p == 0) continue;
        int64_t invNa_s = mod_inv((int64_t)((N % q) * a % q), (int64_t)q);
        if (invNa_s < 0) {
            std::fprintf(stderr, "ERROR: gcd(N, q) != 1\n");
            std::exit(2);
        }
        uint64_t invNa = (q - (uint64_t)invNa_s) % q;
        ld val = -(scale * (S[a] + (ld)wE * S[invNa])) / Om;
        int64_t iv = llroundl(val);
        ld err = fabsl(val - (ld)iv);
        if (err > max_err) max_err = err;
        sym[a] = iv;
        sym[q - a] = iv;
        n_checked++;
    }
    max_err_out = max_err;
    n_checked_out = n_checked;
    return sym;
}

static uint64_t hensel_unit_root(int64_t ap, uint64_t p, uint64_t mod_pk) {
    uint64_t apm = (uint64_t)(((ap % (int64_t)p) + (int64_t)p) % (int64_t)p);
    uint64_t x = apm;
    uint64_t ap_mod = (uint64_t)(((ap % (int64_t)mod_pk) + (int64_t)mod_pk) % (int64_t)mod_pk);
    uint64_t p_mod = p % mod_pk;
    for (int it = 0; it < 16; ++it) {
        uint64_t f = sub_mod(add_mod(mul_mod(x, x, mod_pk), p_mod, mod_pk), mul_mod(ap_mod, x, mod_pk), mod_pk);
        uint64_t df = sub_mod(mul_mod(2, x, mod_pk), ap_mod, mod_pk);
        int64_t inv = mod_inv((int64_t)df, (int64_t)mod_pk);
        if (inv < 0) {
            std::fprintf(stderr, "ERROR: Newton derivative not invertible\n");
            std::exit(2);
        }
        x = sub_mod(x, mul_mod(f, (uint64_t)inv, mod_pk), mod_pk);
    }
    return x;
}

// Exact binomial C(k, j) mod q = p^n tracking p-adic valuation explicitly
static uint64_t binom_mod_pk(uint64_t k, int j, uint64_t p, int n_lvl, uint64_t q) {
    if (j == 0) return 1;
    if (k < (uint64_t)j) return 0;
    int vp = 0;
    uint64_t num = 1, den = 1;
    for (int t = 0; t < j; ++t) {
        uint64_t f = k - (uint64_t)t;
        while (f % p == 0) { f /= p; vp++; }
        num = mul_mod(num, f % q, q);
    }
    for (int t = 1; t <= j; ++t) {
        uint64_t f = (uint64_t)t;
        while (f % p == 0) { f /= p; vp--; }
        den = mul_mod(den, f % q, q);
    }
    if (vp >= n_lvl) return 0;
    uint64_t res = mul_mod(num, (uint64_t)mod_inv((int64_t)den, (int64_t)q), q);
    for (int i = 0; i < vp; ++i) res = mul_mod(res, p, q);
    return res;
}

// Exact log_p(1 + p) / p mod p^e for odd prime p >= 5
static uint64_t log_gamma_unit_mod(uint64_t p, int e) {
    if (e <= 0) return 0;
    uint64_t m = 1;
    for (int i = 0; i < e; ++i) m *= p;
    uint64_t acc = 0;
    // Term k: (-1)^{k-1} * p^{k-1} / k; vanishes when k - 1 - v_p(k) >= e
    for (uint64_t k = 1; ; ++k) {
        uint64_t kk = k;
        int vk = 0;
        while (kk % p == 0) { kk /= p; vk++; }
        int val = (int)(k - 1) - vk;
        if (val >= e && k > p) break;
        if (val < e) {
            uint64_t pk = 1;
            for (int i = 0; i < val; ++i) pk = mul_mod(pk, p, m);
            uint64_t invk = (uint64_t)mod_inv((int64_t)(kk % m), (int64_t)m);
            uint64_t term = mul_mod(pk, invk, m);
            if (k & 1) acc = add_mod(acc, term, m);
            else acc = sub_mod(acc, term, m);
        }
    }
    return acc;
}

struct JobConfig {
    std::string label;
    uint64_t N = 0;
    int rank = 0;
    int wE = 0;
    int disc_sgn = 1;
    ld Om = 0;
    int64_t a1 = 0, a2 = 0, a3 = 0, a4 = 0, a6 = 0;
    std::vector<std::pair<uint64_t, int>> bad;
    uint64_t p = 0;
    int n_lvl = 0;
    ld tol = 1e-13L;
    uint64_t M_override = 0;
    int threads = 2;
    bool has_ap_expect = false;
    int64_t ap_expect = 0;
    bool has_pbsd = false;
    uint64_t tam = 0;
    uint64_t tors = 1;
    int vreg = 0;
    uint64_t regu = 0;
    std::string dump_an;
};

struct JobResult {
    bool ok = false;
    bool err_ok = false;
    bool up_ok = false;
    bool deconv_ok = false;
    bool pbsd_ok = true;
    int64_t ap = 0;
    uint64_t M0 = 0, q = 0;
    ld err0 = 0, err1 = 0, err2 = 0;
    uint64_t up_pass = 0, up_fail = 0;
    uint64_t alpha = 0;
    std::vector<uint64_t> coeffs_raw, coeffs_deconv, m_shift;
    int v_cr = 0;
    uint64_t lhs_u = 0, rhs_u = 0;
    int unit_digits = 0;
    double elapsed_total = 0;
    double t_b0 = 0, t_fft0 = 0, t_mtt = 0;
};

static uint64_t calc_M(uint64_t q, uint64_t N, ld tol) {
    const ld PI = get_pi();
    ld c = (2.0L * PI) / ((ld)q * sqrtl((ld)N));
    return (uint64_t)ceill(-logl(tol) / c);
}

static JobResult run_job(const JobConfig& cfg, bool quiet = false) {
    auto t_start = std::chrono::steady_clock::now();
    JobResult res;

    ECModel E;
    E.init(cfg.a1, cfg.a2, cfg.a3, cfg.a4, cfg.a6, cfg.N, cfg.bad);

    if (cfg.N % cfg.p == 0 || cfg.p < 5 || !is_prime_u64(cfg.p)) {
        std::fprintf(stderr, "ERROR: p=%llu must be a good prime >= 5\n", (unsigned long long)cfg.p);
        std::exit(2);
    }
    int64_t ap = E.compute_ap((uint32_t)cfg.p);
    res.ap = ap;
    if (cfg.has_ap_expect && ap != cfg.ap_expect) {
        std::fprintf(stderr, "ERROR: native a_%llu=%lld != expected %lld\n",
                     (unsigned long long)cfg.p, (long long)ap, (long long)cfg.ap_expect);
        std::exit(2);
    }
    if (ap % (int64_t)cfg.p == 0) {
        std::fprintf(stderr, "ERROR: p=%llu is supersingular (a_p=%lld)\n",
                     (unsigned long long)cfg.p, (long long)ap);
        std::exit(2);
    }

    uint64_t q = 1;
    for (int i = 0; i < cfg.n_lvl; ++i) q *= cfg.p;
    uint64_t qp = q / cfg.p;
    uint64_t qpp = (cfg.n_lvl >= 2) ? (qp / cfg.p) : 0;
    res.q = q;

    uint64_t M0 = cfg.M_override ? cfg.M_override : calc_M(q, cfg.N, cfg.tol);
    uint64_t M1 = cfg.M_override ? std::min(cfg.M_override, calc_M(qp, cfg.N, cfg.tol)) : calc_M(qp, cfg.N, cfg.tol);
    uint64_t M2 = (cfg.n_lvl >= 2)
        ? (cfg.M_override ? std::min(cfg.M_override, calc_M(qpp, cfg.N, cfg.tol)) : calc_M(qpp, cfg.N, cfg.tol))
        : 0;
    if (cfg.M_override && M1 == 0) M1 = M0;
    if (cfg.M_override && cfg.n_lvl >= 2 && M2 == 0) M2 = M0;
    res.M0 = M0;

    if (!cfg.dump_an.empty()) dump_an_native(E, M0, cfg.dump_an);

    ld scale = (cfg.disc_sgn > 0) ? 1.0L : 2.0L;
    SmallCache sc = build_small_cache(E, M0);

    uint64_t cnt0 = 0, cnt1 = 0, cnt2 = 0;
    double tb1 = 0, tfft1 = 0, tb2 = 0, tfft2 = 0;
    auto s_n = compute_level_symbols_fft(E, sc, M0, cfg.N, cfg.wE, scale, cfg.Om, cfg.p, q, cfg.threads,
                                         res.err0, cnt0, res.t_b0, res.t_fft0);
    auto s_nm1 = compute_level_symbols_fft(E, sc, M1, cfg.N, cfg.wE, scale, cfg.Om, cfg.p, qp, cfg.threads,
                                           res.err1, cnt1, tb1, tfft1);
    std::vector<int64_t> s_nm2;
    if (cfg.n_lvl >= 2) {
        s_nm2 = compute_level_symbols_fft(E, sc, M2, cfg.N, cfg.wE, scale, cfg.Om, cfg.p, qpp, cfg.threads,
                                          res.err2, cnt2, tb2, tfft2);
    }

    auto t_mtt0 = std::chrono::steady_clock::now();

    // Exact U_p distribution audit
    if (cfg.n_lvl >= 2) {
        for (uint64_t a = 1; a < qp; ++a) {
            if (a % cfg.p == 0) continue;
            int64_t lhs = 0;
            for (uint64_t k = 0; k < cfg.p; ++k) lhs += s_n[a + k * qp];
            int64_t rhs = ap * s_nm1[a] - s_nm2[a % qpp];
            if (lhs == rhs) res.up_pass++;
            else {
                res.up_fail++;
                if (res.up_fail <= 5) {
                    std::fprintf(stderr, "  U_p FAIL a=%llu/%llu: lhs=%lld rhs=%lld\n",
                                 (unsigned long long)a, (unsigned long long)qp,
                                 (long long)lhs, (long long)rhs);
                }
            }
        }
    }

    // MTT polynomial P_n(E, T) mod (p^n, T^{rank+1})
    uint64_t alpha = hensel_unit_root(ap, cfg.p, q);
    res.alpha = alpha;
    uint64_t inv_alpha = (uint64_t)mod_inv((int64_t)alpha, (int64_t)q);
    uint64_t inv_alpha_n = pow_mod(inv_alpha, (uint64_t)cfg.n_lvl, q);
    uint64_t inv_alpha_np1 = mul_mod(inv_alpha_n, inv_alpha, q);

    uint64_t ord_gamma = qp; // p^{n-1}
    uint64_t gamma = (1 + cfg.p) % q;
    std::vector<uint64_t> gamma_pow(ord_gamma, 1);
    for (uint64_t k = 1; k < ord_gamma; ++k) gamma_pow[k] = mul_mod(gamma_pow[k - 1], gamma, q);
    std::vector<uint64_t> dlog(ord_gamma, 0);
    for (uint64_t k = 0; k < ord_gamma; ++k) dlog[(gamma_pow[k] - 1) / cfg.p] = k;

    int R = cfg.rank;
    std::vector<uint64_t> coeffs(R + 1, 0);
    std::vector<uint64_t> binom(R + 1, 0);
    uint64_t nz_sym = 0;
    for (uint64_t a = 1; a < q; ++a) {
        if (a % cfg.p == 0) continue;
        if (s_n[a] != 0) nz_sym++;
        uint64_t teich = pow_mod(a, ord_gamma, q);
        uint64_t u = mul_mod(a, (uint64_t)mod_inv((int64_t)teich, (int64_t)q), q);
        uint64_t k = dlog[(u - 1) / cfg.p];

        int64_t sn_a = s_n[a];
        int64_t sm_a = s_nm1[a % qp];
        uint64_t t1 = (uint64_t)(((sn_a % (int64_t)q) + (int64_t)q) % (int64_t)q);
        uint64_t t2 = (uint64_t)(((sm_a % (int64_t)q) + (int64_t)q) % (int64_t)q);
        uint64_t mu = sub_mod(mul_mod(inv_alpha_n, t1, q), mul_mod(inv_alpha_np1, t2, q), q);

        for (int j = 0; j <= R; ++j) binom[j] = binom_mod_pk(k, j, cfg.p, cfg.n_lvl, q);
        for (int j = 0; j <= R; ++j) coeffs[j] = add_mod(coeffs[j], mul_mod(mu, binom[j], q), q);
    }

    uint64_t inv_scale = (cfg.disc_sgn > 0) ? 1 : (uint64_t)mod_inv(2, (int64_t)q);
    for (int j = 0; j <= R; ++j) coeffs[j] = mul_mod(coeffs[j], inv_scale, q);
    res.coeffs_raw = coeffs;

    // Automatic exact omega_n(T) = (1+T)^{p^{n-1}} - 1 deconvolution:
    //   P_n(E, T) - omega_n(T) * (m_1 + m_2 T + ... + m_K T^{K-1}) == -L_p(E, T) (mod p^n)
    // Solving m_t (mod p) for t = 1..K kills c_t (mod p^n) and recovers exact c_r (mod p^{n-1})
    // even when r >= p (for r < 2p - 1, K = max(1, r - p + 1) when r >= 2).
    std::vector<uint64_t> deconv = coeffs;
    int K_deconv = 0;
    if (cfg.n_lvl >= 2 && R >= 2) {
        K_deconv = (R >= (int)cfg.p) ? (R - (int)cfg.p + 1) : 1;
        if (K_deconv >= (int)cfg.p) K_deconv = (int)cfg.p - 1;
    }
    res.m_shift.assign((size_t)K_deconv, 0);
    res.deconv_ok = (coeffs[0] == 0);
    for (int t = 1; t <= K_deconv; ++t) {
        uint64_t rem = coeffs[t];
        for (int k = 1; k < t; ++k) {
            uint64_t b = binom_mod_pk(qp, t - k + 1, cfg.p, cfg.n_lvl, q);
            rem = sub_mod(rem, mul_mod(res.m_shift[(size_t)(k - 1)], b, q), q);
        }
        if (rem % qp != 0) {
            res.deconv_ok = false;
            break;
        }
        uint64_t mt = (rem / qp) % cfg.p;
        res.m_shift[(size_t)(t - 1)] = mt;
        for (int j = t; j <= R; ++j) {
            uint64_t b = binom_mod_pk(qp, j - t + 1, cfg.p, cfg.n_lvl, q);
            deconv[j] = sub_mod(deconv[j], mul_mod(mt, b, q), q);
        }
    }
    res.coeffs_deconv = deconv;

    // Valuation of deconv[R] mod qp = p^{n-1} (or mod q if n==1)
    uint64_t cr_mod = (cfg.n_lvl >= 2) ? (deconv[R] % qp) : deconv[R];
    int v_cr = 0;
    if (cr_mod == 0) v_cr = (cfg.n_lvl >= 2) ? (cfg.n_lvl - 1) : 1;
    else {
        uint64_t t = cr_mod;
        while (t % cfg.p == 0) { t /= cfg.p; v_cr++; }
    }
    res.v_cr = v_cr;

    // Optional Strong p-adic BSD unit match check mod p^{n-1}
    if (cfg.has_pbsd && cfg.n_lvl >= 2) {
        uint64_t cinf = (cfg.disc_sgn > 0) ? 2 : 1;
        uint64_t lg_u = log_gamma_unit_mod(cfg.p, cfg.n_lvl - 1);
        uint64_t lg_r = pow_mod(lg_u, (uint64_t)R, qp);
        uint64_t inv_cinf = (uint64_t)mod_inv((int64_t)cinf, (int64_t)qp);
        uint64_t c_corr = mul_mod(sub_mod(0, deconv[R] % qp, qp), inv_cinf, qp);
        uint64_t a_ok = alpha % qp;
        uint64_t lhs = mul_mod(mul_mod(c_corr, lg_r, qp),
                               mul_mod(mul_mod(a_ok, a_ok, qp),
                                       mul_mod(cfg.tors % qp, cfg.tors % qp, qp), qp), qp);
        uint64_t am1 = sub_mod(a_ok, 1 % qp, qp);
        uint64_t rhs = mul_mod(mul_mod(am1, am1, qp),
                               mul_mod(cfg.tam % qp, cfg.regu % qp, qp), qp);
        int v_target = cfg.vreg - R;
        res.unit_digits = (cfg.n_lvl - 1) - v_target;
        res.lhs_u = lhs;
        res.rhs_u = rhs;
        res.pbsd_ok = (lhs == rhs);
        if (v_target < cfg.n_lvl - 1) {
            uint64_t pv = 1;
            for (int i = 0; i < v_target; ++i) pv *= cfg.p;
            res.pbsd_ok = res.pbsd_ok && (v_cr == v_target);
            res.lhs_u = lhs / pv;
            res.rhs_u = rhs / pv;
        }
    }

    auto t_end = std::chrono::steady_clock::now();
    res.t_mtt = std::chrono::duration<double>(t_end - t_mtt0).count();
    res.elapsed_total = std::chrono::duration<double>(t_end - t_start).count();

    res.err_ok = (res.err0 < 1e-9L) && (res.err1 < 1e-9L) && (cfg.n_lvl < 2 || res.err2 < 1e-9L);
    res.up_ok = (cfg.n_lvl < 2) || (res.up_fail == 0);
    res.ok = res.err_ok && res.up_ok && res.deconv_ok && res.pbsd_ok;

    if (!quiet) {
        std::printf("MTT %-10s N=%8llu r=%d p=%4llu n=%d q=%6llu ap=%4lld M=%9llu | "
                    "err=(%.2e,%.2e,%.2e) %s | Up=%llu/%llu %s | nz=%llu/%llu | alpha=%llu | "
                    "t=%.3fs (B=%.3fs FFT=%.3fs MTT=%.3fs)\n",
                    cfg.label.c_str(), (unsigned long long)cfg.N, cfg.rank,
                    (unsigned long long)cfg.p, cfg.n_lvl, (unsigned long long)q,
                    (long long)ap, (unsigned long long)M0,
                    (double)res.err0, (double)res.err1, (double)res.err2,
                    res.err_ok ? "ERR_OK" : "ERR_FAIL",
                    (unsigned long long)res.up_pass, (unsigned long long)(res.up_pass + res.up_fail),
                    res.up_ok ? "UP_OK" : "UP_FAIL",
                    (unsigned long long)nz_sym, (unsigned long long)(q - qp),
                    (unsigned long long)alpha,
                    res.elapsed_total, res.t_b0, res.t_fft0, res.t_mtt);
        std::printf("  RAW    mod %llu:", (unsigned long long)q);
        for (int j = 0; j <= R; ++j) std::printf(" c%d=%llu", j, (unsigned long long)coeffs[j]);
        std::printf("\n  DECONV mod %llu (m=[", (unsigned long long)q);
        for (size_t k = 0; k < res.m_shift.size(); ++k) {
            std::printf("%s%llu", k ? "," : "", (unsigned long long)res.m_shift[k]);
        }
        std::printf("], %s):", res.deconv_ok ? "OK" : "FAIL");
        for (int j = 0; j <= R; ++j) std::printf(" c%d=%llu", j, (unsigned long long)deconv[j]);
        if (cfg.n_lvl >= 2) {
            std::printf(" | mod %llu: c%d=%llu", (unsigned long long)qp, R, (unsigned long long)cr_mod);
            if (cr_mod == 0) std::printf(" (v>=%d)", cfg.n_lvl - 1);
            else {
                uint64_t u = cr_mod;
                for (int i = 0; i < v_cr; ++i) u /= cfg.p;
                std::printf(" (=%llu*%llu^%d)", (unsigned long long)u, (unsigned long long)cfg.p, v_cr);
            }
        }
        std::printf("\n");
        if (cfg.has_pbsd && cfg.n_lvl >= 2) {
            std::printf("  PBSD   vL=%d vR=%d | LHS=%llu RHS=%llu (mod %llu^%d) | %s\n",
                        v_cr, cfg.vreg - R,
                        (unsigned long long)res.lhs_u, (unsigned long long)res.rhs_u,
                        (unsigned long long)cfg.p, std::max(0, res.unit_digits),
                        res.pbsd_ok ? "MATCH=1" : "MATCH=0");
        }
    }
    return res;
}

static std::vector<std::pair<uint64_t, int>> parse_bad(const std::string& s) {
    std::vector<std::pair<uint64_t, int>> res;
    if (s.empty()) return res;
    std::stringstream ss(s);
    std::string tok;
    while (std::getline(ss, tok, ',')) {
        if (tok.empty()) continue;
        size_t col = tok.find(':');
        if (col == std::string::npos) {
            std::fprintf(stderr, "ERROR: bad token '%s' in --bad\n", tok.c_str());
            std::exit(1);
        }
        uint64_t bp = std::strtoull(tok.substr(0, col).c_str(), nullptr, 10);
        int bap = std::atoi(tok.substr(col + 1).c_str());
        res.emplace_back(bp, bap);
    }
    return res;
}

static void parse_coeffs(const std::string& s, int64_t out[5]) {
    std::stringstream ss(s);
    std::string tok;
    int idx = 0;
    while (std::getline(ss, tok, ',')) {
        if (idx >= 5) {
            std::fprintf(stderr, "ERROR: expected 5 Weierstrass coeffs\n");
            std::exit(1);
        }
        out[idx++] = std::strtoll(tok.c_str(), nullptr, 10);
    }
    if (idx != 5) {
        std::fprintf(stderr, "ERROR: expected 5 Weierstrass coeffs, got %d\n", idx);
        std::exit(1);
    }
}

static int run_selftest() {
    std::printf("=== birch_mtt_fft --selftest (native BSGS + 2-thread sqrt(M) + 80-bit Bluestein FFT) ===\n");
    std::vector<JobConfig> tests;

    // 1. 5077a1@7 (n=3, q=343): known Phase VIII c_3 = 87 mod 343, 30 == 30 mod 49
    {
        JobConfig c;
        c.label = "5077a1"; c.N = 5077; c.rank = 3; c.wE = -1; c.disc_sgn = 1;
        c.Om = 2.0758439915434665249420878L;
        c.a1 = 0; c.a2 = 0; c.a3 = 1; c.a4 = -7; c.a6 = 6;
        c.bad = {{5077, -1}};
        c.p = 7; c.n_lvl = 3; c.tol = 1e-13L; c.threads = 2;
        c.has_ap_expect = true; c.ap_expect = -4;
        c.has_pbsd = true; c.tam = 1; c.tors = 1; c.vreg = 3; c.regu = 22;
        tests.push_back(c);
    }
    // 2. 24546a1@5 (n=3, q=125): Rank-3 double zero, v_5(Reg_5)=5 => c_0=c_1=c_2=c_3=0 mod 25
    {
        JobConfig c;
        c.label = "24546a1"; c.N = 24546; c.rank = 3; c.wE = -1; c.disc_sgn = -1;
        c.Om = 3.2566048794345410891175139L;
        c.a1 = 1; c.a2 = 1; c.a3 = 0; c.a4 = -39; c.a6 = 81;
        c.bad = {{2, -1}, {3, -1}, {4091, -1}};
        c.p = 5; c.n_lvl = 3; c.tol = 1e-13L; c.threads = 2;
        c.has_ap_expect = true; c.ap_expect = -3;
        c.has_pbsd = true; c.tam = 4; c.tors = 1; c.vreg = 5; c.regu = 0;
        tests.push_back(c);
    }
    // 3. 234446a1@7 (n=3, q=343): minimal Rank-4, v_7(Reg_7)=5 => Reg/7^4 = 7*34 = 238 mod 49
    {
        JobConfig c;
        c.label = "234446a1"; c.N = 234446; c.rank = 4; c.wE = 1; c.disc_sgn = 1;
        c.Om = 1.4863359236316677680008887L;
        c.a1 = 1; c.a2 = -1; c.a3 = 0; c.a4 = -79; c.a6 = 289;
        c.bad = {{2, -1}, {117223, 1}};
        c.p = 7; c.n_lvl = 3; c.tol = 1e-13L; c.threads = 2;
        c.has_ap_expect = true; c.ap_expect = -5;
        c.has_pbsd = true; c.tam = 2; c.tors = 1; c.vreg = 5; c.regu = 238;
        tests.push_back(c);
    }

    bool all_ok = true;
    for (const auto& t : tests) {
        JobResult r = run_job(t);
        if (!r.ok) all_ok = false;
        if (t.label == "5077a1" && (r.coeffs_raw[3] != 87 || r.coeffs_deconv[3] % 49 != 38)) {
            std::fprintf(stderr, "SELFTEST FAIL: 5077a1 raw_c3=%llu deconv_c3_mod49=%llu\n",
                         (unsigned long long)r.coeffs_raw[3],
                         (unsigned long long)(r.coeffs_deconv[3] % 49));
            all_ok = false;
        }
        if (t.label == "24546a1" && (r.coeffs_deconv[3] % 25 != 0)) {
            std::fprintf(stderr, "SELFTEST FAIL: 24546a1 c3 mod 25 != 0\n");
            all_ok = false;
        }
        if (t.label == "234446a1" && (r.v_cr != 1 || r.lhs_u != 5 || r.rhs_u != 5)) {
            std::fprintf(stderr, "SELFTEST FAIL: 234446a1 v_cr=%d lhs=%llu rhs=%llu\n",
                         r.v_cr, (unsigned long long)r.lhs_u, (unsigned long long)r.rhs_u);
            all_ok = false;
        }
    }
    std::printf("=== SELFTEST %s ===\n", all_ok ? "PASS (3/3)" : "FAIL");
    return all_ok ? 0 : 3;
}

} // namespace

int main(int argc, char** argv) {
    if (argc >= 2 && std::strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    if (argc < 10) {
        std::fprintf(stderr,
            "Usage:\n"
            "  %s --selftest\n"
            "  %s <label> <N> <rank> <wE> <disc_sgn> <Om_plus> <a1,a2,a3,a4,a6> <p> <n> [options]\n",
            argv[0], argv[0]);
        return 1;
    }
    JobConfig cfg;
    cfg.label = argv[1];
    cfg.N = std::strtoull(argv[2], nullptr, 10);
    cfg.rank = std::atoi(argv[3]);
    cfg.wE = std::atoi(argv[4]);
    cfg.disc_sgn = std::atoi(argv[5]);
    cfg.Om = std::strtold(argv[6], nullptr);
    int64_t ws[5];
    parse_coeffs(argv[7], ws);
    cfg.a1 = ws[0]; cfg.a2 = ws[1]; cfg.a3 = ws[2]; cfg.a4 = ws[3]; cfg.a6 = ws[4];
    cfg.p = std::strtoull(argv[8], nullptr, 10);
    cfg.n_lvl = std::atoi(argv[9]);

    for (int i = 10; i < argc; ++i) {
        std::string a = argv[i];
        if (a.rfind("--bad=", 0) == 0) cfg.bad = parse_bad(a.substr(6));
        else if (a.rfind("--tol=", 0) == 0) cfg.tol = std::strtold(a.substr(6).c_str(), nullptr);
        else if (a.rfind("--M=", 0) == 0) cfg.M_override = std::strtoull(a.substr(4).c_str(), nullptr, 10);
        else if (a.rfind("--threads=", 0) == 0) cfg.threads = std::atoi(a.substr(10).c_str());
        else if (a.rfind("--ap=", 0) == 0) { cfg.has_ap_expect = true; cfg.ap_expect = std::strtoll(a.substr(5).c_str(), nullptr, 10); }
        else if (a.rfind("--tam=", 0) == 0) { cfg.has_pbsd = true; cfg.tam = std::strtoull(a.substr(6).c_str(), nullptr, 10); }
        else if (a.rfind("--tors=", 0) == 0) cfg.tors = std::strtoull(a.substr(7).c_str(), nullptr, 10);
        else if (a.rfind("--vreg=", 0) == 0) cfg.vreg = std::atoi(a.substr(7).c_str());
        else if (a.rfind("--regu=", 0) == 0) cfg.regu = std::strtoull(a.substr(7).c_str(), nullptr, 10);
        else if (a.rfind("--dump-an=", 0) == 0) cfg.dump_an = a.substr(10);
        else {
            std::fprintf(stderr, "ERROR: unknown option %s\n", argv[i]);
            return 1;
        }
    }
    JobResult r = run_job(cfg);
    return r.ok ? 0 : 3;
}
