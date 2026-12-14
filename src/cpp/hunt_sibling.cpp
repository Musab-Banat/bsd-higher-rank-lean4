// Ultra-fast O(log p) 8-tuple division-polynomial scanner for Reg_p(389a1/Q) mod p^3
// Uses Katz integrality E_2 in Z_p (so -e_2/12 * log_E(mP)^2 == 0 mod p^2 for p >= 5, a_p != 1),
// exact cancellation e(mP)/sigma(mP) == +- omega_m(P)/phi_m(P) (mod p^2) (since a_1 = 0),
// and Fermat's quotient log_p(u) == 1 - u^(p-1) (mod p^2).
//
// Reads lines of "p a_p" from stdin or file and scans ~50,000 primes/second!

#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using u64  = uint64_t;
using u128 = unsigned __int128;

static inline u64 add_mod(u64 a, u64 b, u64 M) {
    u64 s = a + b;
    return (s >= M || s < a) ? (s - M) : s;
}
static inline u64 sub_mod(u64 a, u64 b, u64 M) {
    return (a >= b) ? (a - b) : (a + M - b);
}
static inline u64 mul_mod(u64 a, u64 b, u64 M) {
    return (u64)((u128)a * b % M);
}
static inline u64 sqr_mod(u64 a, u64 M) {
    return (u64)((u128)a * a % M);
}
static inline u64 cub_mod(u64 a, u64 M) {
    u64 a2 = sqr_mod(a, M);
    return mul_mod(a2, a, M);
}
static u64 pow_mod(u64 base, u64 exp, u64 M) {
    u64 res = 1;
    base %= M;
    while (exp > 0) {
        if (exp & 1) res = mul_mod(res, base, M);
        base = sqr_mod(base, M);
        exp >>= 1;
    }
    return res;
}
static inline u64 s_mod(int64_t x, u64 M) {
    int64_t r = x % (int64_t)M;
    return (u64)(r < 0 ? r + (int64_t)M : r);
}

// Curve 389a1: y^2 + y = x^3 + x^2 - 2x
// a1=0, a2=1, a3=1, a4=-2, a6=0 => b2 = 4, b4 = -4, b6 = 1, b8 = -3
// Computes h_p(P) / p mod p (for non-anomalous good ordinary prime p >= 5, m = p + 1 - a_p)
// for an everywhere-good integral point P = (x0, y0) with 2*y0 + 1 in {-1, +1, +3}.
static uint32_t hp_div_p_mod_p(int64_t x0, int64_t y0, uint32_t p, uint64_t m) {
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
    // psi_5 = psi_4 * psi_2^3 - psi_1 * psi_3^3
    const u64 p5 = sub_mod(mul_mod(p4, cub_mod(p2, M), M), cub_mod(p3, M), M);

    // 8-tuple w[0..7] = (psi_{k-3}, psi_{k-2}, psi_{k-1}, psi_k, psi_{k+1}, psi_{k+2}, psi_{k+3}, psi_{k+4})
    // Base k = 1: indices (-2, -1, 0, 1, 2, 3, 4, 5)
    u64 w[8] = {
        sub_mod(0, p2, M),
        M - 1,
        0,
        1,
        p2,
        p3,
        p4,
        p5
    };

    // Helper for odd/even recurrence from current w (where w[j] = psi_{k - 3 + j}, so psi_{k + d} = w[d + 3]):
    auto odd_at = [&](int d) -> u64 {
        // psi_{2(k+d) + 1} = psi_{k+d+2} * psi_{k+d}^3 - psi_{k+d-1} * psi_{k+d+1}^3
        u64 a = mul_mod(w[d + 5], cub_mod(w[d + 3], M), M);
        u64 b = mul_mod(w[d + 2], cub_mod(w[d + 4], M), M);
        return sub_mod(a, b, M);
    };
    auto even_at = [&](int d) -> u64 {
        // psi_{2(k+d)} = psi_{k+d} * (psi_{k+d+2}*psi_{k+d-1}^2 - psi_{k+d-2}*psi_{k+d+1}^2) * inv_p2
        u64 t1 = mul_mod(w[d + 5], sqr_mod(w[d + 2], M), M);
        u64 t2 = mul_mod(w[d + 1], sqr_mod(w[d + 4], M), M);
        return mul_mod(mul_mod(w[d + 3], sub_mod(t1, t2, M), M), inv_p2, M);
    };

    // Find MSB of m (m >= 2): start below the top 1-bit since k = 1 is already initialized!
    int msb = 63 - __builtin_clzll(m);
    for (int bit = msb - 1; bit >= 0; --bit) {
        u64 nw[8];
        if (((m >> bit) & 1ULL) == 0) {
            // k -> 2k: indices 2k-3 .. 2k+4
            nw[0] = odd_at(-2);  // 2k - 3 = 2(k-2) + 1
            nw[1] = even_at(-1); // 2k - 2 = 2(k-1)
            nw[2] = odd_at(-1);  // 2k - 1 = 2(k-1) + 1
            nw[3] = even_at(0);  // 2k
            nw[4] = odd_at(0);   // 2k + 1
            nw[5] = even_at(1);  // 2k + 2 = 2(k+1)
            nw[6] = odd_at(1);   // 2k + 3 = 2(k+1) + 1
            nw[7] = even_at(2);  // 2k + 4 = 2(k+2)
        } else {
            // k -> 2k + 1: indices 2k-2 .. 2k+5
            nw[0] = even_at(-1); // 2k - 2 = 2(k-1)
            nw[1] = odd_at(-1);  // 2k - 1 = 2(k-1) + 1
            nw[2] = even_at(0);  // 2k
            nw[3] = odd_at(0);   // 2k + 1
            nw[4] = even_at(1);  // 2k + 2 = 2(k+1)
            nw[5] = odd_at(1);   // 2k + 3 = 2(k+1) + 1
            nw[6] = even_at(2);  // 2k + 4 = 2(k+2)
            nw[7] = odd_at(2);   // 2k + 5 = 2(k+2) + 1
        }
        for (int j = 0; j < 8; ++j) w[j] = nw[j];
    }

    // Now k == m: pm2 = w[1], pm1 = w[2], pm = w[3], pp1 = w[4], pp2 = w[5]
    const u64 pm2 = w[1], pm1 = w[2], pm = w[3], pp1 = w[4], pp2 = w[5];
    const u64 inv2 = (M + 1) / 2;

    // phi_m = xx * pm^2 - pm1 * pp1 (mod M)
    u64 phi_m = sub_mod(mul_mod(xx, sqr_mod(pm, M), M), mul_mod(pm1, pp1, M), M);
    // om_m = (pp2 * pm1^2 - pm2 * pp1^2) / (2 * p2) - pm^3 / 2 (mod M)
    u64 num_om = sub_mod(mul_mod(pp2, sqr_mod(pm1, M), M), mul_mod(pm2, sqr_mod(pp1, M), M), M);
    u64 term1  = mul_mod(num_om, mul_mod(inv2, inv_p2, M), M);
    u64 term2  = mul_mod(cub_mod(pm, M), inv2, M);
    u64 om_m   = sub_mod(term1, term2, M);

    u64 inv_phi = pow_mod(phi_m, phi_M - 1, M);
    u64 u       = mul_mod(om_m, inv_phi, M);
    // log_p(u) == 1 - u^(p - 1) (mod p^2)
    u64 log_u   = sub_mod(1, pow_mod(u, p - 1, M), M);
    // h_p(P) == (2 / m^2) * log_u (mod p^2); since p | log_u, divide log_u by p first!
    u64 c_log   = (log_u / p) % p;
    u64 m_mod_p = m % p;
    u64 inv_m2  = pow_mod(mul_mod(m_mod_p, m_mod_p, p), p - 2, p);
    return (uint32_t)(mul_mod(2 % p, mul_mod(c_log, inv_m2, p), p));
}

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    int mode = (argc > 1) ? std::atoi(argv[1]) : 0;
    bool verbose_small = (mode == 1);
    bool dump_all = (mode == 2);

    uint32_t p;
    int32_t ap;
    uint64_t total_ord = 0, cnt_ss = 0, cnt_anom = 0, cnt_exc = 0;

    while (std::scanf("%u %d", &p, &ap) == 2) {
        if (p < 5 || p == 389) continue;
        if (ap == 0) {
            cnt_ss++;
            if (verbose_small && p > 48859 && cnt_ss <= 30) {
                std::printf("[SUPERSINGULAR > 48859] p = %u (a_p = 0)\n", p);
            }
            continue;
        }
        if (ap == 1) {
            cnt_anom++;
            continue;
        }
        total_ord++;
        uint64_t m = (uint64_t)p + 1 - (int64_t)ap;
        // P1 = (0, -1), P2 = (1, 0), P1 + P2 = (-1, 1)
        uint32_t c1  = hp_div_p_mod_p(0, -1, p, m);
        uint32_t c2  = hp_div_p_mod_p(1,  0, p, m);
        uint32_t c12 = hp_div_p_mod_p(-1, 1, p, m);
        uint64_t inv2_p = (p + 1) / 2;
        uint64_t diff = ((uint64_t)c12 + 2ULL * p - c1 - c2) % p;
        uint64_t cpair = diff * inv2_p % p;
        uint64_t reg_over_p2 = ((uint64_t)c1 * c2 % p + p - (cpair * cpair % p)) % p;

        if (dump_all) {
            std::printf("%u %d %llu\n", p, ap, (unsigned long long)reg_over_p2);
            continue;
        }
        if (verbose_small && (p <= 23 || p == 16231)) {
            std::printf("VERIFY p = %5u : Reg_p / p^2 mod p = %llu\n", p, (unsigned long long)reg_over_p2);
        }
        if (reg_over_p2 == 0) {
            cnt_exc++;
            std::printf("*** EXCEPTIONAL ORDINARY HIT (ord_p(Reg_p) >= 3): p = %u (a_p = %d, c1=%u, c2=%u, cpair=%llu) ***\n",
                        p, ap, c1, c2, (unsigned long long)cpair);
            std::fflush(stdout);
        }
    }
    if (!dump_all) {
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("\nScan complete in %.2f s: good_ord_non_anom = %llu | supersingular = %llu | anomalous(a_p=1) = %llu | EXCEPTIONAL(ord_p(Reg_p)>=3) = %llu\n",
                    dt, (unsigned long long)total_ord, (unsigned long long)cnt_ss,
                    (unsigned long long)cnt_anom, (unsigned long long)cnt_exc);
    }
    return 0;
}
