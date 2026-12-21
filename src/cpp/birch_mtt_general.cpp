// General-Conductor Birch-Fricke Modular Symbol & Mazur-Tate-Teitelbaum Solver
// ==============================================================================
// Breaks PARI/GP's O(N) `msfromell` memory wall for large composite conductors
// (e.g. Rank-3 double zero 24546a1@5, Rank-4 234446a1@7, Rank-5 19047851a1@5).
//
// Exact Fricke identity (heuristic 80-bit long double, non-interval):
//   [a / q]_E^+ = -(1 / Omega_E^+) * sum_{n=1}^M (a_n / n) * exp(-c n) *
//                    (cos(2 pi n a / q) + w_E * cos(2 pi n * invNa / q))
// where c = 2*pi / (q * sqrt(N)), invNa = -(N*a)^{-1} mod q, and gcd(q, N) = 1.
// Sign/period convention: outputs -c_inf * c_j(P_n) / scale (scale=1 for disc>0,
// scale=2 for disc<0), where P_n(T) == L_p(T) (mod p^n, omega_{n-1}(T)).
//
// Single-pass optimization:
//   Accumulate B[r] = sum_{n <= M, n == r (mod q)} (a_n / n) * exp(-c n) ONCE
//   in 80-bit `long double`, then evaluate the even cosine transform over
//   a in [1, q/2] with gcd(a, p) = 1 (and at level q/p, q/p^2 for U_p audit!).
//
// Reads raw binary int32_t array a[1..M] (M * 4 bytes) from `an_file`.
// Usage:
//   ./bin/birch_mtt_general <label> <N> <rank> <wE> <disc_sgn> <Om_plus> <p> <ap> <n> <M> <an_file>

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <vector>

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

static uint64_t add_mod(uint64_t a, uint64_t b, uint64_t m) {
    a += b;
    if (a >= m) a -= m;
    return a;
}

static uint64_t sub_mod(uint64_t a, uint64_t b, uint64_t m) {
    return a >= b ? a - b : a + m - b;
}

static uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((__uint128_t)a * b % m);
}

static bool is_prime_u64(uint64_t n) {
    if (n < 2) return false;
    for (uint64_t d = 2; d * d <= n; ++d) if (n % d == 0) return false;
    return true;
}

static uint64_t must_mod_inv(int64_t a, int64_t m, const char* ctx) {
    int64_t inv = mod_inv(a, m);
    if (inv < 0) {
        std::fprintf(stderr, "ERROR: mod_inv failed in %s (a=%lld, m=%lld)\n", ctx, (long long)a, (long long)m);
        std::exit(2);
    }
    return (uint64_t)inv;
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

// Compute exact unit root alpha of X^2 - ap*X + p = 0 mod p^k (good ordinary p, ap % p != 0)
static uint64_t hensel_unit_root(int64_t ap, uint64_t p, uint64_t mod_pk) {
    uint64_t apm = (uint64_t)(((ap % (int64_t)p) + (int64_t)p) % (int64_t)p);
    uint64_t x = apm;
    uint64_t ap_mod = (uint64_t)(((ap % (int64_t)mod_pk) + (int64_t)mod_pk) % (int64_t)mod_pk);
    uint64_t p_mod = p % mod_pk;
    // Newton iteration: x <- x - (x^2 - ap*x + p) / (2x - ap) mod mod_pk
    for (int it = 0; it < 12; ++it) {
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

// Compute scaled integer modular symbols 2*[a/q]_E^+ (or [a/q]_E^+ if disc>0)
static std::vector<int64_t> compute_level_symbols(
    const std::vector<int32_t>& an, uint64_t M,
    uint64_t N, int wE, long double scale, long double Om,
    uint64_t p, uint64_t q, long double& max_err_out, uint64_t& n_checked_out)
{
    const long double PI = acosl(-1.0L);
    const long double c = (2.0L * PI) / ((long double)q * sqrtl((long double)N));

    // Precompute B[r] with Kahan summation in single pass over n = 1..M
    std::vector<long double> B(q, 0.0L), comp(q, 0.0L);
    uint64_t r = 1 % q;
    long double exp_step = expl(-c);
    long double e = exp_step;
    bool tail_small = false;
    for (uint64_t n = 1; n <= M; ++n) {
        if ((n & 4095) == 0) e = expl(-c * (long double)n);
        if (e < 1e-20L) { tail_small = true; break; }
        int32_t a_n = an[n - 1];
        if (a_n != 0) {
            long double y = ((long double)a_n * e) / (long double)n - comp[r];
            long double t = B[r] + y;
            comp[r] = (t - B[r]) - y;
            B[r] = t;
        }
        e *= exp_step;
        r++;
        if (r == q) r = 0;
    }
    if (!tail_small && expl(-c * (long double)M) > 1e-12L) {
        std::fprintf(stderr, "WARNING: M=%llu may truncate tail (exp(-cM)=%.2e) at q=%llu\n",
                     (unsigned long long)M, (double)expl(-c * (long double)M), (unsigned long long)q);
    }

    // Precompute cos(2*pi*k/q) for k = 0..q-1
    std::vector<long double> cosTab(q);
    for (uint64_t k = 0; k < q; ++k) {
        cosTab[k] = cosl((2.0L * PI * (long double)k) / (long double)q);
    }

    std::vector<int64_t> sym(q, 0);
    long double max_err = 0.0L;
    uint64_t n_checked = 0;

    if (q == 1) {
        // [0/1]_+ = L(E, 1) / Om_plus (always 0 for rank >= 1)
        long double val = -(scale * (1.0L + (long double)wE) * B[0]) / Om;
        if (!std::isfinite(val) || fabsl(val) > 9.0e18L) { std::fprintf(stderr, "ERROR: non-finite/overflow [0/1]_+\n"); std::exit(2); }
        int64_t iv = llroundl(val);
        max_err = fabsl(val - (long double)iv);
        sym[0] = iv;
        n_checked = 1;
        max_err_out = max_err;
        n_checked_out = n_checked;
        return sym;
    }

    uint64_t half = q / 2;
    for (uint64_t a = 1; a <= half; ++a) {
        if (a % p == 0) continue;
        int64_t na_mod = (int64_t)((__uint128_t)(N % q) * (__uint128_t)a % (__uint128_t)q);
        int64_t invNa_s = mod_inv(na_mod, (int64_t)q);
        if (invNa_s < 0) {
            std::fprintf(stderr, "ERROR: gcd(N, q) != 1\n");
            std::exit(2);
        }
        uint64_t invNa = (q - (uint64_t)invNa_s) % q;
        long double s1 = 0.0L, s2 = 0.0L;
        uint64_t k1 = 0, k2 = 0;
        for (uint64_t j = 0; j < q; ++j) {
            long double bj = B[j];
            if (bj != 0.0L) {
                s1 += bj * cosTab[k1];
                s2 += bj * cosTab[k2];
            }
            k1 += a; if (k1 >= q) k1 -= q;
            k2 += invNa; if (k2 >= q) k2 -= q;
        }
        long double val = -(scale * (s1 + (long double)wE * s2)) / Om;
        if (!std::isfinite(val) || fabsl(val) > 9.0e18L) { std::fprintf(stderr, "ERROR: non-finite/overflow symbol at a=%llu/%llu\n", (unsigned long long)a, (unsigned long long)q); std::exit(2); }
        int64_t iv = llroundl(val);
        long double err = fabsl(val - (long double)iv);
        if (err > max_err) max_err = err;
        sym[a] = iv;
        sym[q - a] = iv; // even (+) symbol
        n_checked++;
    }
    max_err_out = max_err;
    n_checked_out = n_checked;
    return sym;
}

int main(int argc, char** argv) {
    if (argc < 12) {
        std::fprintf(stderr,
            "Usage: %s <label> <N> <rank> <wE> <disc_sgn> <Om_plus> <p> <ap> <n> <M> <an_file>\n",
            argv[0]);
        return 1;
    }
    const char* label = argv[1];
    uint64_t N = std::strtoull(argv[2], nullptr, 10);
    int rank = std::atoi(argv[3]);
    int wE = std::atoi(argv[4]);
    int disc_sgn = std::atoi(argv[5]);
    long double Om = std::strtold(argv[6], nullptr);
    uint64_t p = std::strtoull(argv[7], nullptr, 10);
    int64_t ap = std::strtoll(argv[8], nullptr, 10);
    int n_lvl = std::atoi(argv[9]);
    uint64_t M = std::strtoull(argv[10], nullptr, 10);
    const char* an_file = argv[11];

    // Load a_1..a_M
    std::vector<int32_t> an(M);
    std::ifstream ifs(an_file, std::ios::binary);
    if (!ifs) {
        std::fprintf(stderr, "ERROR: cannot open %s\n", an_file);
        return 1;
    }
    ifs.read(reinterpret_cast<char*>(an.data()), (std::streamsize)(M * sizeof(int32_t)));
    if ((uint64_t)ifs.gcount() != M * sizeof(int32_t)) {
        std::fprintf(stderr, "ERROR: short read from %s (got %lld, expected %llu)\n",
                     an_file, (long long)ifs.gcount(), (unsigned long long)(M * sizeof(int32_t)));
        return 1;
    }

    if (p < 5 || !is_prime_u64(p) || n_lvl < 2 || M == 0 || Om <= 0.0L || !std::isfinite(Om) || (disc_sgn != 1 && disc_sgn != -1) || rank < 0) {
        std::fprintf(stderr, "ERROR: invalid arguments (require prime p>=5, n>=2, M>0, Om>0, disc_sgn in {-1,1})\n");
        return 1;
    }
    // For disc > 0, E.omega[1] already makes [a/q]_+ an integer; for disc < 0, 2*[a/q]_+ is an integer.
    long double scale = (disc_sgn > 0) ? 1.0L : 2.0L;

    uint64_t q = 1;
    for (int i = 0; i < n_lvl; ++i) {
        if (q > ((uint64_t)INT64_MAX) / p) { std::fprintf(stderr, "ERROR: q=p^n overflow\n"); return 1; }
        q *= p;
    }
    uint64_t qp = q / p;
    uint64_t qpp = (n_lvl >= 2) ? (qp / p) : 0;

    long double err0 = 0, err1 = 0, err2 = 0;
    uint64_t cnt0 = 0, cnt1 = 0, cnt2 = 0;
    auto s_n = compute_level_symbols(an, M, N, wE, scale, Om, p, q, err0, cnt0);
    auto s_nm1 = compute_level_symbols(an, M, N, wE, scale, Om, p, qp, err1, cnt1);
    std::vector<int64_t> s_nm2;
    if (n_lvl >= 2) s_nm2 = compute_level_symbols(an, M, N, wE, scale, Om, p, qpp, err2, cnt2);

    // Exact U_p distribution audit: sum_{k=0}^{p-1} [(a + k*qp)/q]_+ == ap*[a/qp]_+ - [a/qpp]_+
    uint64_t up_bad = 0, up_ok = 0;
    if (n_lvl >= 2) {
        for (uint64_t a = 1; a < qp; ++a) {
            if (a % p == 0) continue;
            int64_t lhs = 0;
            for (uint64_t k = 0; k < p; ++k) lhs += s_n[a + k * qp];
            int64_t rhs = ap * s_nm1[a] - s_nm2[a % qpp];
            if (lhs == rhs) up_ok++;
            else {
                up_bad++;
                if (up_bad <= 5) {
                    std::fprintf(stderr, "  U_p FAIL a=%llu/%llu: lhs=%lld rhs=%lld\n",
                                 (unsigned long long)a, (unsigned long long)qp,
                                 (long long)lhs, (long long)rhs);
                }
            }
        }
    }

    // Compute exact MTT series P_n(E, T) = sum_{a in (Z/qZ)^x} mu_alpha(a/q) * (1+T)^{k(a)} mod (q, T^{rank+1})
    uint64_t alpha = hensel_unit_root(ap, p, q);
    uint64_t inv_alpha = must_mod_inv((int64_t)alpha, (int64_t)q, "alpha");
    uint64_t inv_alpha_n = pow_mod(inv_alpha, (uint64_t)n_lvl, q);
    uint64_t inv_alpha_np1 = mul_mod(inv_alpha_n, inv_alpha, q);

    // Compute log_gamma exponent k(a) such that a == omega(a) * (1+p)^{k(a)} (mod q)
    // Build table of (1+p)^k mod q for k = 0..q/p - 1
    uint64_t ord_gamma = qp; // p^{n-1}
    uint64_t gamma = (1 + p) % q;
    std::vector<uint64_t> gamma_pow(ord_gamma, 1);
    for (uint64_t k = 1; k < ord_gamma; ++k) gamma_pow[k] = mul_mod(gamma_pow[k - 1], gamma, q);

    // Compute map from 1-units (u == 1 mod p) -> k in [0, ord_gamma)
    std::vector<uint64_t> dlog(ord_gamma, 0);
    for (uint64_t k = 0; k < ord_gamma; ++k) {
        uint64_t idx = (gamma_pow[k] - 1) / p;
        dlog[idx] = k;
    }

    // Binomial coefficients C(k, j) mod q for j = 0..rank
    int R = rank;
    std::vector<uint64_t> coeffs(R + 1, 0);
    std::vector<uint64_t> binom(R + 1, 0);
    uint64_t nz_sym = 0;
    for (uint64_t a = 1; a < q; ++a) {
        if (a % p == 0) continue;
        if (s_n[a] != 0) nz_sym++;
        // Teichmuller omega(a) = a^{p^{n-1}} mod q
        uint64_t teich = pow_mod(a, ord_gamma, q);
        uint64_t inv_t = must_mod_inv((int64_t)teich, (int64_t)q, "teich");
        uint64_t u = mul_mod(a, inv_t, q); // == 1 (mod p)
        uint64_t k = dlog[(u - 1) / p];

        int64_t sn_a = s_n[a];
        int64_t sm_a = s_nm1[a % qp];
        uint64_t t1 = ((uint64_t)(((sn_a % (int64_t)q) + (int64_t)q) % (int64_t)q));
        uint64_t t2 = ((uint64_t)(((sm_a % (int64_t)q) + (int64_t)q) % (int64_t)q));
        uint64_t mu = sub_mod(mul_mod(inv_alpha_n, t1, q), mul_mod(inv_alpha_np1, t2, q), q);

        // Compute binom(k, j) mod q sequentially without dividing by j! (use Pascal or small prod/inv)
        binom[0] = 1;
        for (int j = 1; j <= R; ++j) {
            if (k < (uint64_t)j) binom[j] = 0;
            else {
                // Exact C(k, j) mod q for arbitrary j by tracking exact p-adic valuations
                uint64_t num = 1, den = 1;
                int64_t e_p = 0;
                for (int t = 0; t < j; ++t) {
                    uint64_t fn = k - (uint64_t)t;
                    while (fn % p == 0) { fn /= p; e_p++; }
                    num = mul_mod(num, fn % q, q);
                    uint64_t fd = (uint64_t)(t + 1);
                    while (fd % p == 0) { fd /= p; e_p--; }
                    den = mul_mod(den, fd % q, q);
                }
                uint64_t val_b = mul_mod(num, must_mod_inv((int64_t)den, (int64_t)q, "binom_den"), q);
                if (e_p > 0) val_b = mul_mod(val_b, pow_mod(p, (uint64_t)e_p, q), q);
                binom[j] = val_b;
            }
        }
        for (int j = 0; j <= R; ++j) {
            coeffs[j] = add_mod(coeffs[j], mul_mod(mu, binom[j], q), q);
        }
    }

    // Divide out scale (2 if disc < 0) modulo q (safe since p >= 5 is odd)
    uint64_t inv_scale = (disc_sgn > 0) ? 1 : must_mod_inv(2, (int64_t)q, "scale");
    for (int j = 0; j <= R; ++j) coeffs[j] = mul_mod(coeffs[j], inv_scale, q);

    bool err_ok = (err0 < 1e-7L) && (err1 < 1e-7L) && (n_lvl < 2 || err2 < 1e-7L);
    bool up_pass = (n_lvl < 2) || (up_bad == 0);

    std::printf("MTT %-10s N=%8llu r=%d p=%4llu n=%d q=%5llu ap=%4lld | err=(%.2e,%.2e,%.2e) %s | Up=%llu/%llu %s | nz=%llu/%llu | alpha=%llu\n",
                label, (unsigned long long)N, rank, (unsigned long long)p, n_lvl, (unsigned long long)q,
                (long long)ap, (double)err0, (double)err1, (double)err2,
                err_ok ? "ERR_OK" : "ERR_FAIL",
                (unsigned long long)up_ok, (unsigned long long)(up_ok + up_bad),
                up_pass ? "UP_OK" : "UP_FAIL",
                (unsigned long long)nz_sym, (unsigned long long)(q - qp),
                (unsigned long long)alpha);
    std::printf("  COEFFS mod %llu:", (unsigned long long)q);
    for (int j = 0; j <= R; ++j) std::printf(" c%d=%llu", j, (unsigned long long)coeffs[j]);
    // Compute exact p-adic valuation of c_R mod q
    uint64_t cr = coeffs[R];
    int v_cr = 0;
    if (cr == 0) v_cr = n_lvl;
    else {
        uint64_t t = cr;
        while (t % p == 0) { t /= p; v_cr++; }
        std::printf(" (=%llu*%llu^%d)", (unsigned long long)t, (unsigned long long)p, v_cr);
    }
    int max_vp = 0;
    for (int j = 1; j <= R; ++j) { int vj = 0; int t = j; while (t % (int)p == 0) { t /= (int)p; vj++; } if (vj > max_vp) max_vp = vj; }
    int valid_exp = (n_lvl - 1 > max_vp) ? (n_lvl - 1 - max_vp) : 0;
    std::printf(" [omega_%d valid mod %llu^%d]\n", n_lvl - 1, (unsigned long long)p, valid_exp);
    if (argc >= 13 && std::strncmp(argv[12], "--dump-sym=", 11) == 0) {
        const char* outp = argv[12] + 11;
        FILE* fp = std::fopen(outp, "w");
        if (!fp) { std::fprintf(stderr, "ERROR: cannot write %s\n", outp); return 2; }
        std::fprintf(fp, "# %s p=%llu n=%d ap=%lld scale=%d\n",
                     label, (unsigned long long)p, n_lvl, (long long)ap, (disc_sgn > 0) ? 1 : 2);
        std::fprintf(fp, "S0 %llu:", (unsigned long long)q);
        for (uint64_t a = 1; a < q; ++a) if (a % p != 0) std::fprintf(fp, " %llu:%lld", (unsigned long long)a, (long long)s_n[a]);
        std::fprintf(fp, "\nS1 %llu:", (unsigned long long)qp);
        for (uint64_t a = 1; a < qp; ++a) if (a % p != 0) std::fprintf(fp, " %llu:%lld", (unsigned long long)a, (long long)s_nm1[a]);
        if (n_lvl >= 2) {
            std::fprintf(fp, "\nS2 %llu:", (unsigned long long)qpp);
            if (qpp == 1) std::fprintf(fp, " 0:%lld", (long long)s_nm2[0]);
            else for (uint64_t a = 1; a < qpp; ++a) if (a % p != 0) std::fprintf(fp, " %llu:%lld", (unsigned long long)a, (long long)s_nm2[a]);
        }
        std::fprintf(fp, "\n");
        std::fclose(fp);
    }
    return (err_ok && up_pass) ? 0 : 3;
}
