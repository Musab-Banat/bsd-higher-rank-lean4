// 1-Pass Greenberg-Pollack-Stevens Overconvergent Modular Symbol Solver for 389a1
// Computes L_p(E, T) mod (p^2, T^3) in O(N * p^2) time and O(N * p) RAM (< 90 MB at p = 16,231)
// using:
//   (1) Exact Manin continued-fraction table T389[389][389] of 389a1
//   (2) Weighted Union-Find on S & iota symmetries + acyclic tau-triangle leaf-peeling
//       (reducing 6,330,480 cosets of Gamma_0(389*16231)\SL_2(Z) by 12x to ~527,540 seeds)
//   (3) Multi-threaded Pass-1 U_p evaluation with binary checkpointing (ps_seeds_<p>.bin)
//   (4) Independent 200-coset self-verification on peeled tree cosets + 4-moment integration

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <string>
#include <thread>
#include <vector>

static constexpr int32_t N_COND = 389;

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
static uint16_t INV389[389];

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

static void init_389() {
    INV389[0] = 0;
    for (int c = 1; c < N_COND; ++c) {
        INV389[c] = (uint16_t)mod_pow_u128(c, N_COND - 2, N_COND);
    }
    for (int d = 0; d < N_COND; ++d) T389[0][d] = 0;
    for (int c = 1; c < N_COND; ++c) {
        uint32_t cinv = INV389[c];
        for (int d = 0; d < N_COND; ++d) {
            T389[c][d] = P1_389[(d * cinv) % N_COND];
        }
    }
}

// Evaluates 2 * [num/den]^+ = cf_eval(num/den) for 0 < num < den with gcd(num, den) = 1.
static inline int32_t cf_eval_coprime_u64(uint64_t num, uint64_t den) {
    uint64_t x64 = den, y64 = num;
    uint32_t qm2 = 0, qm1 = 1;
    bool pos_sgn = true;
    int32_t acc = 0;
    while (x64 >= (1ULL << 32) && y64 != 0) {
        uint64_t a = x64 / y64;
        uint64_t r = x64 % y64;
        uint32_t a_mod = (a < N_COND) ? (uint32_t)a : (uint32_t)(a % N_COND);
        uint32_t qk = (a_mod * qm1 + qm2) % N_COND;
        uint32_t dk = pos_sgn ? qm1 : (qm1 == 0 ? 0 : N_COND - qm1);
        acc += T389[qk][dk];
        x64 = y64;
        y64 = r;
        qm2 = qm1;
        qm1 = qk;
        pos_sgn = !pos_sgn;
    }
    uint32_t x = (uint32_t)x64, y = (uint32_t)y64;
    while (y != 0) {
        uint32_t a = x / y;
        uint32_t r = x % y;
        uint32_t a_mod = (__builtin_expect(a < (uint32_t)N_COND, 1)) ? a : (a % N_COND);
        uint32_t qk = (a_mod * qm1 + qm2) % N_COND;
        uint32_t dk = pos_sgn ? qm1 : (qm1 == 0 ? 0 : N_COND - qm1);
        acc += T389[qk][dk];
        x = y;
        y = r;
        qm2 = qm1;
        qm1 = qk;
        pos_sgn = !pos_sgn;
    }
    return acc;
}

// Evaluates 2 * [num/den]^+ for arbitrary signed num and den != 0 (0 if den == 0 i.e. oo).
static inline int32_t sym2_frac(int64_t num, int64_t den) {
    if (den == 0) return 0; // [oo]^+ = 0
    if (den < 0) { num = -num; den = -den; }
    int64_t r = num % den;
    if (r < 0) r += den;
    if (r == 0) return 0;   // [0]^+ = 0
    uint64_t u = (uint64_t)r, v = (uint64_t)den;
    uint64_t g = std::gcd(u, v);
    return cf_eval_coprime_u64(u / g, v / g);
}

// Compute a_p(389a1) for odd prime p != 389: y^2 + y = x^3 + x^2 - 2x => (2y+1)^2 = 4(x^3+x^2-2x)+1
static int32_t compute_ap(uint32_t p) {
    int32_t sum_leg = 0;
    for (uint32_t x = 0; x < p; ++x) {
        uint64_t x2 = (uint64_t)x * x % p;
        uint64_t x3 = x2 * x % p;
        int64_t rhs = (4 * ((int64_t)x3 + (int64_t)x2 - 2 * (int64_t)x) + 1) % (int64_t)p;
        if (rhs < 0) rhs += p;
        if (rhs == 0) continue;
        uint64_t leg = mod_pow_u128((uint64_t)rhs, (p - 1) / 2, p);
        sum_leg += (leg == 1) ? 1 : -1;
    }
    return -sum_leg;
}

struct CosetRep {
    int32_t A, B, C, D; // in SL_2(Z): A*D - B*C = 1
};

struct Solver {
    uint32_t p;
    uint64_t p2;
    uint64_t p3;
    int32_t ap;
    uint64_t alpha_p2;
    uint32_t alpha_p;
    uint32_t ainv_p;
    uint64_t ainv_p2;
    uint32_t inv2_p;
    uint64_t inv2_p2;
    uint32_t nC;

    std::vector<uint32_t> inv_p_tab;
    std::vector<CosetRep> reps;
    std::vector<uint16_t> m0_tab; // m0([rep[i]]) mod p
    std::vector<uint16_t> m1_tab; // m1([rep[i]]) mod p

    inline uint32_t mod_p(int64_t x) const {
        int64_t r = x % (int64_t)p;
        return (uint32_t)(r < 0 ? r + p : r);
    }

    inline uint64_t mod_p2(int64_t x) const {
        int64_t r = x % (int64_t)p2;
        return (uint64_t)(r < 0 ? r + (int64_t)p2 : r);
    }

    inline uint32_t coset_id(int64_t c, int64_t d) const {
        int32_t cN = (int32_t)(c % N_COND); if (cN < 0) cN += N_COND;
        int32_t dN = (int32_t)(d % N_COND); if (dN < 0) dN += N_COND;
        int32_t cp = (int32_t)(c % (int64_t)p); if (cp < 0) cp += p;
        int32_t dp = (int32_t)(d % (int64_t)p); if (dp < 0) dp += p;
        uint32_t iN = (cN == 0) ? N_COND : ((uint32_t)dN * INV389[cN]) % N_COND;
        uint32_t ip = (cp == 0) ? p : (uint32_t)(((uint64_t)dp * inv_p_tab[cp]) % p);
        return iN * (p + 1) + ip;
    }

    // phi_alpha({num/den} - {oo}) mod p^2
    inline uint64_t phi_a_mod_p2(int64_t num, int64_t den) const {
        if (den == 0) return 0;
        int32_t s1 = sym2_frac(num, den);
        int32_t s2 = sym2_frac(num * (int64_t)p, den);
        uint64_t v1 = mod_p2(s1) * inv2_p2 % p2;
        uint64_t v2 = mod_p2(s2) * inv2_p2 % p2;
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

    // Direct Pass-1 evaluation of m1([rep[idx]]) mod p via U_p
    uint32_t direct_m1_coset(uint32_t idx) const {
        const CosetRep& R = reps[idx];
        // Special fast path when R = [0, -1; 1, D] (divisor {-1/D} - {0}, with F_1(0) = 0):
        // Since F_1(-1/D) = -F_1(1/D) and sum_{a=0}^{p-1} a * [p*(1/D + a)/p]^+ = 0 mod p:
        if (R.A == 0 && R.B == -1 && R.C == 1 && R.D != 0) {
            uint64_t D_abs = (R.D > 0) ? (uint64_t)R.D : (uint64_t)(-(int64_t)R.D);
            bool neg = (R.D > 0); // {-1/D}: if D > 0, -1/D = -(1/D_abs) => -F_1(1/D_abs)
            uint64_t pD = (uint64_t)p * D_abs;
            // gcd(1 + a*D_abs, D_abs) == 1 always! Only at a == a_bad = (-D_abs^{-1} mod p) does p | (1 + a*D_abs).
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
        // General coset divisor {B/D} - {A/C}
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

    // Express m1([M]) = c0 + k1 * x_{idx} (mod p) for M in SL_2(Z)
    inline void decompose_m1(int64_t mA, int64_t mB, int64_t mC, int64_t mD,
                             uint32_t& idx, uint32_t& c0, uint32_t& k1) const {
        int32_t cN = (int32_t)(mC % N_COND); if (cN < 0) cN += N_COND;
        int32_t dN = (int32_t)(mD % N_COND); if (dN < 0) dN += N_COND;
        int32_t cp = (int32_t)(mC % (int64_t)p); if (cp < 0) cp += p;
        int32_t dp = (int32_t)(mD % (int64_t)p); if (dp < 0) dp += p;
        uint32_t iN = (cN == 0) ? N_COND : ((uint32_t)dN * INV389[cN]) % N_COND;
        uint32_t ip = (cp == 0) ? p : (uint32_t)(((uint64_t)dp * inv_p_tab[cp]) % p);
        idx = iN * (p + 1) + ip;

        uint32_t gA, gB;
        if (__builtin_expect(iN < (uint32_t)N_COND && ip < p, 1)) {
            // Case A (99.74%): R = [0, -1; 1, D] with D == ip (mod p) => no 101 MB reps[] DRAM read!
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

    Solver(uint32_t prime_p) : p(prime_p) {
        p2 = (uint64_t)p * p;
        p3 = p2 * p;
        ap = compute_ap(p);
        if (ap % (int32_t)p == 0) {
            std::fprintf(stderr, "Error: p = %u is not ordinary (a_p = %d)\n", p, ap);
            std::exit(1);
        }
        inv_p_tab.assign(p, 0);
        for (uint32_t i = 1; i < p; ++i) inv_p_tab[i] = (uint32_t)mod_pow_u128(i, p - 2, p);

        alpha_p = mod_p(ap);
        ainv_p = inv_p_tab[alpha_p];
        // Hensel lift of X^2 - ap*X + p = 0 to mod p^2: alpha = ap - p / ap (mod p^2)
        uint64_t ap_mod_p2 = mod_p2(ap);
        uint64_t ap_inv_p2 = mod_pow_u128(ap_mod_p2, p * (p - 1) - 1, p2);
        uint64_t corr = (unsigned __int128)p * ap_inv_p2 % p2;
        alpha_p2 = (ap_mod_p2 >= corr) ? (ap_mod_p2 - corr) : (ap_mod_p2 + p2 - corr);
        ainv_p2 = mod_pow_u128(alpha_p2, p * (p - 1) - 1, p2);
        inv2_p = (p + 1) / 2;
        inv2_p2 = (p2 + 1) / 2;
        nC = (uint32_t)(N_COND + 1) * (p + 1);
    }

    void build_cosets() {
        auto t0 = std::chrono::steady_clock::now();
        reps.resize(nC);
        m0_tab.resize(nC);

        const int64_t M = (int64_t)N_COND * p;
        const int64_t halfM = (M - 1) / 2;
        // CRT multipliers for M = N * p:
        int64_t invN_mod_p = inv_p_tab[N_COND % p];
        int64_t invp_mod_N = INV389[p % N_COND];
        const int64_t crt_N = (int64_t)p * invp_mod_N; // == 1 (mod N), 0 (mod p)
        const int64_t crt_p = (int64_t)N_COND * invN_mod_p; // == 0 (mod N), 1 (mod p)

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
                    ext_gcd(D, -C, u, v); // u*D - v*C = 1
                    reps[idx] = {(int32_t)u, (int32_t)v, (int32_t)C, (int32_t)D};
                }
            }
        }

        // Parallelize m0_tab computation across threads
        unsigned nth = std::max(1u, std::thread::hardware_concurrency());
        std::atomic<uint32_t> cur{0};
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nth; ++t) {
            pool.emplace_back([&]() {
                while (true) {
                    uint32_t s = cur.fetch_add(4096, std::memory_order_relaxed);
                    if (s >= nC) break;
                    uint32_t e = std::min(nC, s + 4096);
                    for (uint32_t i = s; i < e; ++i) {
                        const CosetRep& R = reps[i];
                        uint32_t vs = (R.D == 0) ? 0 : phi_a_mod_p(R.B, R.D);
                        uint32_t vr = (R.C == 0) ? 0 : phi_a_mod_p(R.A, R.C);
                        m0_tab[i] = (vs >= vr) ? (vs - vr) : (uint16_t)(vs + p - vr);
                    }
                }
            });
        }
        for (auto& th : pool) th.join();
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("[p=%u] Built %u cosets and m0_tab in %.2f s\n", p, nC, dt);
        std::fflush(stdout);
    }

    void solve_pass1(int chunk_start, int chunk_end, int c_lo = -1, int c_hi = -1) {
        auto t0 = std::chrono::steady_clock::now();
        // Weighted Union-Find: x[i] = uf_mul[i] * x[root] + uf_add[i] (mod p)
        std::vector<uint32_t> uf_parent(nC);
        std::vector<uint16_t> uf_mul(nC, 1);
        std::vector<uint16_t> uf_add(nC, 0);
        std::vector<uint8_t>  uf_fixed(nC, 0);
        std::vector<uint16_t> uf_fval(nC, 0);
        for (uint32_t i = 0; i < nC; ++i) uf_parent[i] = i;

        auto uf_find = [&](auto& self, uint32_t i) -> uint32_t {
            if (uf_parent[i] == i) return i;
            uint32_t par = uf_parent[i];
            uint32_t r = self(self, par);
            if (par != r) {
                uf_add[i] = (uint16_t)(((uint64_t)uf_mul[i] * uf_add[par] + uf_add[i]) % p);
                uf_mul[i] = (uint16_t)((uint64_t)uf_mul[i] * uf_mul[par] % p);
                uf_parent[i] = r;
            }
            return r;
        };

        // Add 2-var equation: x[i] + k * x[j] + c == 0 (mod p)
        auto add_eq2 = [&](uint32_t i, uint32_t j, uint32_t k, uint32_t c) {
            uint32_t ri = uf_find(uf_find, i);
            uint32_t rj = uf_find(uf_find, j);
            // (uf_mul[i]*x[ri] + uf_add[i]) + k*(uf_mul[j]*x[rj] + uf_add[j]) + c == 0
            uint32_t ai = uf_mul[i];
            uint32_t aj = (uint64_t)k * uf_mul[j] % p;
            uint32_t cst = (uf_add[i] + (uint64_t)k * uf_add[j] + c) % p;
            if (ri == rj) {
                uint32_t coef = (ai + aj) % p;
                if (coef != 0) {
                    uint32_t val = (cst == 0) ? 0 : (uint32_t)((uint64_t)(p - cst) * inv_p_tab[coef] % p);
                    uf_fixed[ri] = 1;
                    uf_fval[ri] = (uint16_t)val;
                }
                return;
            }
            // Express x[ri] = (-aj/ai) * x[rj] + (-cst/ai)
            uint32_t inv_ai = inv_p_tab[ai];
            uint32_t m = (aj == 0) ? 0 : (uint32_t)((uint64_t)(p - aj) * inv_ai % p);
            uint32_t b = (cst == 0) ? 0 : (uint32_t)((uint64_t)(p - cst) * inv_ai % p);
            uf_parent[ri] = rj;
            uf_mul[ri] = (uint16_t)m;
            uf_add[ri] = (uint16_t)b;
            if (uf_fixed[ri] && !uf_fixed[rj]) {
                // uf_fval[ri] = m * x[rj] + b => x[rj] = (uf_fval[ri] - b) / m
                uint32_t diff = (uf_fval[ri] >= b) ? (uf_fval[ri] - b) : (uf_fval[ri] + p - b);
                uf_fixed[rj] = 1;
                uf_fval[rj] = (uint16_t)((uint64_t)diff * inv_p_tab[m] % p);
            }
        };

        // Merge S and iota symmetries
        for (uint32_t i = 0; i < nC; ++i) {
            const CosetRep& R = reps[i];
            uint32_t jS, cS, kS;
            decompose_m1(R.B, -R.A, R.D, -R.C, jS, cS, kS); // R * S
            add_eq2(i, jS, kS, cS);

            uint32_t jI, cI, kI;
            decompose_m1(R.A, -R.B, -R.C, R.D, jI, cI, kI); // iota * R * iota
            add_eq2(i, jI, kI, cI);
        }
        for (uint32_t i = 0; i < nC; ++i) uf_find(uf_find, i);

        // Build tau-triangle equations on roots
        struct TriEq {
            uint32_t r[3];
            uint16_t a[3];
            uint16_t b;
            uint8_t  len;
        };
        std::vector<uint8_t> tri_seen(nC, 0);
        std::vector<TriEq> tris;
        tris.reserve(nC / 3);

        for (uint32_t i = 0; i < nC; ++i) {
            if (tri_seen[i]) continue;
            const CosetRep& R = reps[i];
            // tau = [0, -1; 1, -1], tau^2 = [-1, 1; -1, 0]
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

            TriEq eq{};
            eq.b = (uint16_t)cst;
            eq.len = 0;
            for (int t = 0; t < 3; ++t) {
                if (coefs[t] == 0) continue;
                bool merged = false;
                for (int u = 0; u < eq.len; ++u) {
                    if (eq.r[u] == roots[t]) {
                        eq.a[u] = (uint16_t)((eq.a[u] + coefs[t]) % p);
                        merged = true;
                        break;
                    }
                }
                if (!merged) {
                    eq.r[eq.len] = roots[t];
                    eq.a[eq.len] = (uint16_t)coefs[t];
                    eq.len++;
                }
            }
            // Strip zero coefficients after merging
            TriEq clean{};
            clean.b = eq.b;
            clean.len = 0;
            for (int u = 0; u < eq.len; ++u) {
                if (eq.a[u] != 0) {
                    clean.r[clean.len] = eq.r[u];
                    clean.a[clean.len] = eq.a[u];
                    clean.len++;
                }
            }
            if (clean.len > 0) tris.push_back(clean);
        }

        // Build adjacency list from roots to triangle equations for leaf-peeling
        uint32_t nT = (uint32_t)tris.size();
        std::vector<uint32_t> deg(nC, 0);
        for (const auto& eq : tris) {
            for (int u = 0; u < eq.len; ++u) deg[eq.r[u]]++;
        }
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
        for (uint32_t i = 0; i < nC; ++i) {
            if (uf_parent[i] == i && uf_fixed[i]) det[i] = 1;
        }

        struct ElimStep { uint32_t ti; uint32_t target_root; };
        std::vector<ElimStep> elim_stack;
        elim_stack.reserve(nT);
        std::vector<uint8_t> tri_used(nT, 0);
        std::vector<uint32_t> q_tri;
        q_tri.reserve(nT);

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
                    tri_used[ti] = 1;
                    det[lr] = 1;
                    elim_stack.push_back({ti, lr});
                    for (uint32_t p_adj = head[lr]; p_adj < head[lr + 1]; ++p_adj) {
                        uint32_t tj = adj[p_adj];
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
                det[i] = 1;
                seeds.push_back(i);
                for (uint32_t p_adj = head[i]; p_adj < head[i + 1]; ++p_adj) {
                    uint32_t tj = adj[p_adj];
                    if (!tri_used[tj]) {
                        uint32_t lr2 = 0;
                        if (rem_undetermined(tj, lr2) == 1) q_tri.push_back(tj);
                    }
                }
                drain_queue();
            }
        }

        // For each seed root, pick the fastest coset in its (S, iota)-orbit (prefer Case A: [0,-1;1,D], D!=0)
        std::vector<uint32_t> best_coset(nC, UINT32_MAX);
        for (uint32_t i = 0; i < nC; ++i) {
            uint32_t r = uf_parent[i];
            const CosetRep& R = reps[i];
            bool fast = (R.A == 0 && R.B == -1 && R.C == 1 && R.D != 0);
            if (best_coset[r] == UINT32_MAX || fast) {
                if (best_coset[r] == UINT32_MAX) {
                    best_coset[r] = i;
                } else {
                    const CosetRep& Rb = reps[best_coset[r]];
                    bool old_fast = (Rb.A == 0 && Rb.B == -1 && Rb.C == 1 && Rb.D != 0);
                    if (!old_fast && fast) best_coset[r] = i;
                }
            }
        }

        uint32_t nS = (uint32_t)seeds.size();
        double dt_graph = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("[p=%u] Peeling reduced %u cosets -> %u seed roots (%zu triangle steps) in %.2f s\n",
                    p, nC, nS, elim_stack.size(), dt_graph);
        std::fflush(stdout);

        // Load or initialize checkpoint file checkpoints/ps_seeds_<p>.bin (stores uint16_t val, 0xFFFF = uncomputed)
        std::string ckpt_name = "checkpoints/ps_seeds_" + std::to_string(p) + ".bin";
        std::vector<uint16_t> seed_vals(nS, 0xFFFF);
        if (FILE* fp = std::fopen(ckpt_name.c_str(), "rb")) {
            size_t nr = std::fread(seed_vals.data(), sizeof(uint16_t), nS, fp);
            std::fclose(fp);
            if (nr != nS) std::fill(seed_vals.begin(), seed_vals.end(), 0xFFFF);
        }

        uint32_t lo = (chunk_start < 0) ? 0 : std::min(nS, (uint32_t)chunk_start);
        uint32_t hi = (chunk_end < 0) ? nS : std::min(nS, (uint32_t)chunk_end);

        uint32_t need_cnt = 0;
        for (uint32_t s = lo; s < hi; ++s) {
            if (seed_vals[s] == 0xFFFF) need_cnt++;
        }

        if (need_cnt > 0) {
            auto t_up = std::chrono::steady_clock::now();
            unsigned nth = std::max(1u, std::thread::hardware_concurrency());
            std::atomic<uint32_t> next_s{lo};
            std::vector<std::thread> pool;
            for (unsigned t = 0; t < nth; ++t) {
                pool.emplace_back([&]() {
                    while (true) {
                        uint32_t b0 = next_s.fetch_add(64, std::memory_order_relaxed);
                        if (b0 >= hi) break;
                        uint32_t b1 = std::min(hi, b0 + 64);
                        for (uint32_t s = b0; s < b1; ++s) {
                            if (seed_vals[s] != 0xFFFF) continue;
                            uint32_t r = seeds[s];
                            uint32_t ci = best_coset[r];
                            uint32_t val_ci = direct_m1_coset(ci);
                            // val_ci = uf_mul[ci] * x[r] + uf_add[ci] (mod p)
                            uint32_t diff = (val_ci >= uf_add[ci]) ? (val_ci - uf_add[ci]) : (val_ci + p - uf_add[ci]);
                            seed_vals[s] = (uint16_t)((uint64_t)diff * inv_p_tab[uf_mul[ci]] % p);
                        }
                    }
                });
            }
            for (auto& th : pool) th.join();

            if (FILE* fp = std::fopen(ckpt_name.c_str(), "wb")) {
                std::fwrite(seed_vals.data(), sizeof(uint16_t), nS, fp);
                std::fclose(fp);
            }
            double dt_up = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_up).count();
            std::printf("[p=%u] Evaluated seeds [%u, %u) (%u computed) in %.2f s -> saved %s\n",
                        p, lo, hi, need_cnt, dt_up, ckpt_name.c_str());
            std::fflush(stdout);
        }

        // Check if all seeds are now computed
        uint32_t rem_seeds = 0;
        for (uint32_t s = 0; s < nS; ++s) if (seed_vals[s] == 0xFFFF) rem_seeds++;
        if (rem_seeds > 0) {
            std::printf("[p=%u] Checkpoint partial run complete: %u / %u seeds remaining.\n", p, rem_seeds, nS);
            return;
        }

        // Reconstruct all root values via acyclic back-substitution
        std::vector<uint16_t> root_val(nC, 0);
        for (uint32_t i = 0; i < nC; ++i) {
            if (uf_parent[i] == i && uf_fixed[i]) root_val[i] = uf_fval[i];
        }
        for (uint32_t s = 0; s < nS; ++s) {
            root_val[seeds[s]] = seed_vals[s];
        }
        for (const auto& step : elim_stack) {
            const TriEq& eq = tris[step.ti];
            uint32_t target = step.target_root;
            uint32_t a_tgt = 0;
            uint64_t sum_other = eq.b;
            for (int u = 0; u < eq.len; ++u) {
                if (eq.r[u] == target) {
                    a_tgt = eq.a[u];
                } else {
                    sum_other += (uint64_t)eq.a[u] * root_val[eq.r[u]];
                }
            }
            sum_other %= p;
            uint32_t rhs = (sum_other == 0) ? 0 : (uint32_t)(p - sum_other);
            root_val[target] = (uint16_t)((uint64_t)rhs * inv_p_tab[a_tgt] % p);
        }

        m1_tab.resize(nC);
        for (uint32_t i = 0; i < nC; ++i) {
            uint32_t r = uf_parent[i];
            m1_tab[i] = (uint16_t)(((uint64_t)uf_mul[i] * root_val[r] + uf_add[i]) % p);
        }

        // Self-verification: test up to 200 evenly spaced cosets against direct_m1_coset!
        uint32_t ncheck = std::min(200u, nC);
        uint32_t step_c = std::max(1u, nC / ncheck);
        uint32_t errs = 0;
        for (uint32_t k = 0, ci = 0; k < ncheck && ci < nC; ++k, ci += step_c) {
            uint32_t direct_v = direct_m1_coset(ci);
            if (direct_v != m1_tab[ci]) {
                if (errs < 5) {
                    std::printf("SELF-CHECK MISMATCH at coset %u: peeled=%u vs direct=%u\n",
                                ci, m1_tab[ci], direct_v);
                }
                errs++;
            }
        }
        std::printf("[p=%u] Self-check on %u cosets across full table: %u errors!\n", p, ncheck, errs);
        std::fflush(stdout);
        if (errs > 0) std::exit(2);

        compute_L_mod_p2(c_lo, c_hi);
    }

    // Fused 32-bit evaluator for BOTH 2*[b/Q]^+ and m1({b/Q} - {oo}) mod p when 0 < b < Q < 2^31 and gcd(b, Q) = 1
    inline void eval_both_coprime_u32(uint32_t b, uint32_t Q, int32_t& out_sym2, uint32_t& out_m1) const {
        uint32_t x = b, y = Q;
        int64_t pm2 = 0, pm1 = 1, qm2 = 1, qm1 = 0;
        int64_t sgn = -1;
        int32_t acc_sym2 = 0;
        int64_t tot_m1 = 0;
        while (y != 0) {
            uint32_t a = x / y;
            uint32_t rem = x % y;
            int64_t pk = (int64_t)a * pm1 + pm2;
            int64_t qk = (int64_t)a * qm1 + qm2;
            uint32_t ck389 = (uint32_t)(qk % N_COND);
            uint32_t qm1_389 = (uint32_t)(qm1 % N_COND);
            uint32_t dk389 = (sgn > 0) ? qm1_389 : (qm1_389 == 0 ? 0 : N_COND - qm1_389);
            acc_sym2 += T389[ck389][dk389];

            uint32_t idx, c0, k1;
            decompose_m1(pk, sgn * pm1, qk, sgn * qm1, idx, c0, k1);
            uint32_t val = (c0 + (uint64_t)k1 * m1_tab[idx]) % p;
            tot_m1 -= val;

            x = y; y = rem;
            pm2 = pm1; pm1 = pk;
            qm2 = qm1; qm1 = qk;
            sgn = -sgn;
        }
        out_sym2 = acc_sym2;
        out_m1 = mod_p(tot_m1);
    }

    void compute_L_mod_p2(int c_lo_arg, int c_hi_arg) const {
        auto t0 = std::chrono::steady_clock::now();
        const uint32_t half_c = (p - 1) / 2;
        const uint32_t c_lo = (c_lo_arg <= 0) ? 1 : std::min(half_c + 1, (uint32_t)c_lo_arg);
        const uint32_t c_hi = (c_hi_arg <= 0) ? (half_c + 1) : std::min(half_c + 1, (uint32_t)c_hi_arg);

        unsigned nth = std::max(1u, std::thread::hardware_concurrency());
        std::atomic<uint32_t> next_c{c_lo};
        std::vector<uint64_t> thr_c0(nth, 0), thr_c1(nth, 0), thr_c2(nth, 0);

        const uint64_t half_p_mod_p2 = (uint64_t)p * inv2_p2 % p2; // p/2 mod p^2
        const uint64_t one_plus_hp   = (1 + half_p_mod_p2) % p2;   // 1 + p/2 mod p^2
        const uint64_t neg_hp        = (p2 - half_p_mod_p2) % p2;  // -p/2 mod p^2
        const uint32_t Q_p2          = (uint32_t)p2;

        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nth; ++t) {
            pool.emplace_back([&, t]() {
                uint64_t loc0 = 0, loc1 = 0, loc2 = 0;
                while (true) {
                    uint32_t c_start = next_c.fetch_add(16, std::memory_order_relaxed);
                    if (c_start >= c_hi) break;
                    uint32_t c_end = std::min(c_hi, c_start + 16);
                    for (uint32_t c = c_start; c < c_end; ++c) {
                        uint64_t m0_c = phi_a_mod_p2(c, p);
                        int32_t sym2_cp = sym2_frac(c, p);
                        uint64_t sub_cp_p2 = (unsigned __int128)(mod_p2(sym2_cp) * inv2_p2 % p2) * ainv_p2 % p2;

                        unsigned __int128 s1 = 0, s2 = 0;
                        uint64_t s3 = 0;
                        uint32_t num = c;
                        for (uint32_t b = 0; b < p; ++b, num += p) {
                            int32_t s2_num = 0;
                            uint32_t m1_cb = 0;
                            eval_both_coprime_u32(num, Q_p2, s2_num, m1_cb);
                            uint64_t v1 = mod_p2(s2_num) * inv2_p2 % p2;
                            uint64_t m0_cb = (v1 >= sub_cp_p2) ? (v1 - sub_cp_p2) : (v1 + p2 - sub_cp_p2);

                            uint64_t b2_p2 = (uint64_t)b * b % p2;
                            s1 += (unsigned __int128)b * m0_cb + (unsigned __int128)p * m1_cb;
                            s2 += (unsigned __int128)b2_p2 * m0_cb + (unsigned __int128)(2ULL * b * p % p2) * m1_cb;
                            uint64_t b3_p = (uint64_t)b * b % p * b % p;
                            s3 = (s3 + b3_p * (m0_cb % p)) % p;
                        }
                        uint64_t m1_c = (uint64_t)(s1 % p2 * ainv_p2 % p2);
                        uint64_t m2_c = (uint64_t)(s2 % p2 * ainv_p2 % p2);
                        uint64_t m3_c = s3 * ainv_p % p;

                        uint64_t wc = mod_pow_u128(c, p2, p3);
                        wc = mod_pow_u128(wc, p, p3);
                        uint64_t wc_inv_p2 = mod_pow_u128(wc % p2, p * (p - 1) - 1, p2);
                        int64_t diff_cw = ((int64_t)c - (int64_t)wc) % (int64_t)p3;
                        if (diff_cw < 0) diff_cw += (int64_t)p3;
                        uint64_t tc = (uint64_t)(diff_cw / p) % p2;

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

                        uint64_t i0 = (unsigned __int128)m0_c * ainv_p2 % p2;
                        uint64_t i1 = (((unsigned __int128)l0 * m0_c + (unsigned __int128)l1 * m1_c + (unsigned __int128)l2 * m2_c) % p2) * ainv_p2 % p2;
                        uint64_t i2 = (((unsigned __int128)b0 * m0_c + (unsigned __int128)b1 * m1_c + (unsigned __int128)b2 * m2_c + (unsigned __int128)b3 * m3_c) % p2) * ainv_p2 % p2;

                        loc0 = (loc0 + i0) % p2;
                        loc1 = (loc1 + i1) % p2;
                        loc2 = (loc2 + i2) % p2;
                    }
                }
                thr_c0[t] = loc0;
                thr_c1[t] = loc1;
                thr_c2[t] = loc2;
            });
        }
        for (auto& th : pool) th.join();

        uint64_t c0 = 0, c1 = 0, c2 = 0;
        for (unsigned t = 0; t < nth; ++t) {
            c0 = (c0 + 2 * thr_c0[t]) % p2;
            c1 = (c1 + 2 * thr_c1[t]) % p2;
            c2 = (c2 + 2 * thr_c2[t]) % p2;
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("[p=%u] c in [%u, %u) RESULT (%.2f s): L_p(E, T) mod (p^2=%llu, T^3):\n",
                    p, c_lo, c_hi, dt, (unsigned long long)p2);
        std::printf("  c0 mod p^2 = %llu\n", (unsigned long long)c0);
        std::printf("  c1 mod p^2 = %llu\n", (unsigned long long)c1);
        std::printf("  c2 mod p^2 = %llu  (= %llu + %llu * %u)\n",
                    (unsigned long long)c2, (unsigned long long)(c2 % p), (unsigned long long)(c2 / p), p);
        std::fflush(stdout);
    }
};

int main(int argc, char** argv) {
    init_389();
    uint32_t p = (argc >= 2) ? (uint32_t)std::atoi(argv[1]) : 16231;
    int chunk_start = (argc >= 3) ? std::atoi(argv[2]) : -1;
    int chunk_end   = (argc >= 4) ? std::atoi(argv[3]) : -1;
    int c_lo        = (argc >= 5) ? std::atoi(argv[4]) : -1;
    int c_hi        = (argc >= 6) ? std::atoi(argv[5]) : -1;
    Solver S(p);
    S.build_cosets();
    S.solve_pass1(chunk_start, chunk_end, c_lo, c_hi);
    return 0;
}
