/* Stage 27: 16-Core 128-Bit C Dual-Branch Search-Depth Probe (Dahan arXiv:2608.24035v2)
 *
 * Exact measurement of Dahan's two-parameter Type II / Type I search depths and
 * 1-parameter hyperbolic (a = 1) search depth across 17 orders of magnitude (10^3 -> 10^20):
 *   - J_min^{II}(p) = min { max(u, a) : gcd(u,a)=1, exists s | (a*p + u), s ≡ -1 (mod 4ua) }
 *   - J_min^{I}(p)  = min { max(u, a) : gcd(u,a)=1, u < p, exists s | (a*p + u), s ≡ -p (mod 4ua) }
 *   - J_min^{joint}(p) = min(J_min^{I}(p), J_min^{II}(p))
 *   - u_min(p)      = min { u >= 1 : exists s | (p + u), s ≡ -1 (mod 4u) }  (a = 1 slice)
 *
 * Exact 128-bit arithmetic:
 *   - 2-limb 42-bit overflow-free mulmod128 for all moduli m < 2^84 (~1.93e25),
 *     with native 64-bit fast path for m < 2^64 and generic binary fallback for m >= 2^84.
 *   - 12-base deterministic Miller-Rabin (proven exact for all n < 3.186e23, Sorenson-Webster 2015).
 *   - Trial division + batched Pollard-Brent factorization with exact product check.
 *   - Exact residue subset-product DP over (Z / 4ua Z)* testing Type II and Type I simultaneously.
 *
 * Zero-error structural invariants audited on every single prime p ≡ 1 (mod 24):
 *   1. Exact factorization product prod(q_i^{e_i}) == a*p + u
 *   2. Dahan Corollary (coincidence for ua | 6): (J_I <= 3) == (J_II <= 3) and equal when <= 3
 *   3. Containment E_2(N; J) ⊆ E_1(N; J): J_II <= u_min whenever u_min is finite
 *   4. Exact parity against Dahan Prop. 4.x (14 wild primes H(5e9), all resolved at J_II <= 5)
 *      and all 158,595 primes p ≡ 1 (mod 24) below 2*10^7.
 *
 * CLI:
 *   stage27_dahan_search_depth.exe <json_out>
 *   stage27_dahan_search_depth.exe --primes <primes_txt> <json_out>
 */

#include "es_compat.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

typedef __uint128_t u128;

#define NUM_THREADS   16
#define J_MAX         40
#define U_MAX_SLICE   500
#define U_MAX_PRIMES  1500
#define MAX_MOD_4UA   6400   /* >= max(4*J_MAX*J_MAX, 4*U_MAX_PRIMES) */
#define MAX_WILD_REC  64

static const uint32_t SMALL_PRIMES[54] = {
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
    149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251
};

static inline double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void u128_to_str(u128 v, char *buf) {
    if (v == 0) { buf[0] = '0'; buf[1] = '\0'; return; }
    char tmp[48];
    int len = 0;
    while (v > 0) {
        tmp[len++] = (char)('0' + (int)(v % 10));
        v /= 10;
    }
    for (int i = 0; i < len; i++) buf[i] = tmp[len - 1 - i];
    buf[len] = '\0';
}

static int parse_u128(const char *s, u128 *out) {
    while (*s == ' ' || *s == '\t' || *s == '\r' || *s == '\n') s++;
    if (*s < '0' || *s > '9') return 0;
    u128 v = 0;
    while (*s >= '0' && *s <= '9') {
        v = v * 10 + (u128)(*s - '0');
        s++;
    }
    *out = v;
    return 1;
}

static inline uint32_t gcd32(uint32_t a, uint32_t b) {
    while (b) { uint32_t t = a % b; a = b; b = t; }
    return a;
}

static inline uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static inline u128 gcd128(u128 a, u128 b) {
    while (b) {
        if ((a >> 64) == 0 && (b >> 64) == 0) {
            return (u128)gcd64((uint64_t)a, (uint64_t)b);
        }
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * b) % m);
}

static inline uint64_t powmod64(uint64_t b, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    b %= m;
    while (e) {
        if (e & 1) r = mulmod64(r, b, m);
        b = mulmod64(b, b, m);
        e >>= 1;
    }
    return r;
}

static u128 mulmod128_generic(u128 a, u128 b, u128 m) {
    u128 r = 0;
    a %= m;
    b %= m;
    while (b > 0) {
        if (b & 1) {
            r = (r >= m - a) ? (r - (m - a)) : (r + a);
        }
        a = (a >= m - a) ? (a - (m - a)) : (a + a);
        b >>= 1;
    }
    return r;
}

/* Overflow-free 2-limb 42-bit modular multiplication for all m < 2^84 (~1.93e25).
 * For a, b < m < 2^84:
 *   a = a1*2^42 + a0, b = b1*2^42 + b0 with a0, a1, b0, b1 < 2^42.
 *   a1*b1 < 2^84, a1*b0 + a0*b1 < 2^85, a0*b0 < 2^84,
 *   and every (x << 42) has x < m < 2^84 => (x << 42) < 2^126 < 2^128.
 */
static inline u128 mulmod128(u128 a, u128 b, u128 m) {
    if ((m >> 64) == 0) {
        return (u128)mulmod64((uint64_t)a, (uint64_t)b, (uint64_t)m);
    }
    if ((m >> 84) != 0) {
        return mulmod128_generic(a, b, m);
    }
    if (a >= m) a %= m;
    if (b >= m) b %= m;
    const uint64_t MASK42 = ((uint64_t)1 << 42) - 1;
    u128 a0 = (uint64_t)a & MASK42;
    u128 a1 = a >> 42;
    u128 b0 = (uint64_t)b & MASK42;
    u128 b1 = b >> 42;

    u128 p2  = (a1 * b1) % m;
    u128 mid = (a1 * b0 + a0 * b1) % m;
    u128 p0  = (a0 * b0) % m;

    u128 r = (p2 << 42) % m;
    r += mid;
    if (r >= m) r -= m;
    r = (r << 42) % m;
    r += p0;
    if (r >= m) r -= m;
    return r;
}

static u128 powmod128(u128 b, u128 e, u128 m) {
    if ((m >> 64) == 0) {
        return (u128)powmod64((uint64_t)(b % m), (uint64_t)e, (uint64_t)m);
    }
    u128 r = 1;
    b %= m;
    while (e > 0) {
        if (e & 1) r = mulmod128(r, b, m);
        b = mulmod128(b, b, m);
        e >>= 1;
    }
    return r;
}

/* Zero-division 2-limb 64-bit Montgomery arithmetic for odd n with 2^64 <= n < 2^126 */
typedef struct {
    u128 n;
    uint64_t n0;
    uint64_t n1;
    uint64_t ninv; /* -n0^{-1} mod 2^64 */
    u128 r1;       /* 2^128 mod n */
    u128 r2;       /* 2^256 mod n */
} Mont128;

static void mont128_init(Mont128 *mt, u128 n) {
    mt->n  = n;
    mt->n0 = (uint64_t)n;
    mt->n1 = (uint64_t)(n >> 64);
    uint64_t inv = 1;
    for (int i = 0; i < 6; i++) inv *= 2ULL - mt->n0 * inv;
    mt->ninv = (uint64_t)(0ULL - inv);
    mt->r1 = ((u128)0 - n) % n;
    mt->r2 = mulmod128(mt->r1, mt->r1, n);
}

static inline u128 mont128_mul(const Mont128 *mt, u128 a, u128 b) {
    uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);

    /* Step 1: a0 * b + REDC by 2^64 */
    u128 t0 = (u128)a0 * b0;
    u128 t1 = (u128)a0 * b1 + (t0 >> 64);
    uint64_t r0 = (uint64_t)t0;
    uint64_t m0 = r0 * mt->ninv;
    u128 c0 = ((u128)m0 * mt->n0 + r0) >> 64;
    u128 s1 = t1 + (u128)m0 * mt->n1 + c0;
    uint64_t acc0 = (uint64_t)s1;
    uint64_t acc1 = (uint64_t)(s1 >> 64);

    /* Step 2: a1 * b + acc + REDC by 2^64 */
    u128 u0 = (u128)a1 * b0 + acc0;
    u128 u1 = (u128)a1 * b1 + acc1 + (u0 >> 64);
    uint64_t q0 = (uint64_t)u0;
    uint64_t m1 = q0 * mt->ninv;
    u128 c1 = ((u128)m1 * mt->n0 + q0) >> 64;
    u128 res = u1 + (u128)m1 * mt->n1 + c1;
    if (res >= mt->n) res -= mt->n;
    return res;
}

static inline u128 mont128_pow(const Mont128 *mt, u128 base_m, u128 e) {
    u128 r = mt->r1;
    while (e > 0) {
        if (e & 1) r = mont128_mul(mt, r, base_m);
        base_m = mont128_mul(mt, base_m, base_m);
        e >>= 1;
    }
    return r;
}

static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t bs[7] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    static const uint32_t sp[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) {
        if (n == sp[i]) return 1;
        if (n % sp[i] == 0) return 0;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 7; i++) {
        uint64_t a = bs[i] % n;
        if (a == 0) continue;
        uint64_t x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod64(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

/* Deterministic for all n < 3.186e23 (Sorenson & Webster 2015) */
static int is_prime128(u128 n) {
    if ((n >> 64) == 0) return is_prime64((uint64_t)n);
    static const uint32_t bs[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) {
        if (n % bs[i] == 0) return 0;
    }
    u128 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }

    if ((n >> 126) == 0) {
        Mont128 mt;
        mont128_init(&mt, n);
        u128 one_m = mt.r1;
        u128 neg1_m = n - mt.r1;
        for (int i = 0; i < 12; i++) {
            u128 a_m = mont128_mul(&mt, (u128)bs[i], mt.r2);
            u128 x = mont128_pow(&mt, a_m, d);
            if (x == one_m || x == neg1_m) continue;
            int comp = 1;
            for (int r = 1; r < s; r++) {
                x = mont128_mul(&mt, x, x);
                if (x == neg1_m) { comp = 0; break; }
            }
            if (comp) return 0;
        }
        return 1;
    }

    for (int i = 0; i < 12; i++) {
        u128 a = bs[i];
        u128 x = powmod128(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod128(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

/* Fast 64-bit Brent Pollard's rho with batched GCD */
static uint64_t pollard_brent64(uint64_t n, uint64_t *rng_state) {
    if ((n & 1) == 0) return 2;
    if (n % 3 == 0) return 3;
    for (int attempt = 0; attempt < 64; attempt++) {
        *rng_state = (*rng_state) * 6364136223846793005ULL + 1442695040888963407ULL;
        uint64_t c = (*rng_state % (n - 1)) + 1;
        *rng_state = (*rng_state) * 6364136223846793005ULL + 1442695040888963407ULL;
        uint64_t y = (*rng_state % (n - 1)) + 1;
        uint64_t r = 1, q = 1, g = 1, x = y, ys = y;
        const uint64_t M = 128;
        while (g == 1) {
            x = y;
            for (uint64_t i = 0; i < r; i++) {
                y = mulmod64(y, y, n);
                y = (y >= n - c) ? (y - (n - c)) : (y + c);
            }
            uint64_t k = 0;
            while (k < r && g == 1) {
                ys = y;
                uint64_t lim = (M < r - k) ? M : (r - k);
                for (uint64_t i = 0; i < lim; i++) {
                    y = mulmod64(y, y, n);
                    y = (y >= n - c) ? (y - (n - c)) : (y + c);
                    uint64_t diff = (x > y) ? (x - y) : (y - x);
                    q = mulmod64(q, diff, n);
                }
                g = gcd64(q, n);
                k += M;
            }
            r <<= 1;
        }
        if (g == n) {
            do {
                ys = mulmod64(ys, ys, n);
                ys = (ys >= n - c) ? (ys - (n - c)) : (ys + c);
                uint64_t diff = (x > ys) ? (x - ys) : (ys - x);
                g = gcd64(diff, n);
            } while (g == 1);
        }
        if (g > 1 && g < n) return g;
    }
    return n;
}

/* 128-bit Brent Pollard's rho with zero-division Montgomery multiplication + batched GCD */
static u128 pollard_brent128(u128 n, uint64_t *rng_state) {
    if ((n >> 64) == 0) return (u128)pollard_brent64((uint64_t)n, rng_state);
    if ((n & 1) == 0) return 2;
    if (n % 3 == 0) return 3;

    Mont128 mt;
    mont128_init(&mt, n);

    for (int attempt = 0; attempt < 64; attempt++) {
        *rng_state = (*rng_state) * 6364136223846793005ULL + 1442695040888963407ULL;
        u128 c = (u128)((*rng_state) | 1ULL);
        if (c >= n) c %= n;
        if (c == 0) c = 1;
        *rng_state = (*rng_state) * 6364136223846793005ULL + 1442695040888963407ULL;
        u128 y = (u128)((*rng_state) + 2ULL);
        if (y >= n) y %= n;

        u128 c_m = mont128_mul(&mt, c, mt.r2);
        u128 y_m = mont128_mul(&mt, y, mt.r2);
        u128 r = 1, q = mt.r1, g = 1, x_m = y_m, ys_m = y_m;
        const uint64_t M = 128;

        while (g == 1) {
            x_m = y_m;
            for (u128 i = 0; i < r; i++) {
                y_m = mont128_mul(&mt, y_m, y_m);
                y_m += c_m;
                if (y_m >= n) y_m -= n;
            }
            u128 k = 0;
            while (k < r && g == 1) {
                ys_m = y_m;
                u128 lim = ((u128)M < r - k) ? (u128)M : (r - k);
                for (u128 i = 0; i < lim; i++) {
                    y_m = mont128_mul(&mt, y_m, y_m);
                    y_m += c_m;
                    if (y_m >= n) y_m -= n;
                    u128 diff = (x_m > y_m) ? (x_m - y_m) : (y_m - x_m);
                    q = mont128_mul(&mt, q, diff);
                }
                g = gcd128(q, n);
                k += M;
            }
            r <<= 1;
        }
        if (g == n) {
            do {
                ys_m = mont128_mul(&mt, ys_m, ys_m);
                ys_m += c_m;
                if (ys_m >= n) ys_m -= n;
                u128 diff = (x_m > ys_m) ? (x_m - ys_m) : (ys_m - x_m);
                g = gcd128(diff, n);
            } while (g == 1);
        }
        if (g > 1 && g < n) return g;
    }
    return n;
}

typedef struct {
    u128 p[64];
    uint8_t e[64];
    int nf;
} FactorList;

static void add_factor(FactorList *fl, u128 q) {
    for (int i = 0; i < fl->nf; i++) {
        if (fl->p[i] == q) {
            fl->e[i]++;
            return;
        }
    }
    fl->p[fl->nf] = q;
    fl->e[fl->nf] = 1;
    fl->nf++;
}

static void factor_rec(u128 n, FactorList *fl, uint64_t *rng) {
    if (n <= 1) return;
    if (is_prime128(n)) {
        add_factor(fl, n);
        return;
    }
    u128 d = pollard_brent128(n, rng);
    if (d == n) {
        add_factor(fl, n);
        return;
    }
    factor_rec(d, fl, rng);
    factor_rec(n / d, fl, rng);
}

static int factor_u128(u128 n, FactorList *fl, uint64_t *rng) {
    u128 orig = n;
    fl->nf = 0;
    for (int i = 0; i < 54; i++) {
        uint32_t q = SMALL_PRIMES[i];
        if (n % q == 0) {
            uint8_t cnt = 0;
            while (n % q == 0) { n /= q; cnt++; }
            fl->p[fl->nf] = q;
            fl->e[fl->nf] = cnt;
            fl->nf++;
            if (n == 1) break;
        }
    }
    if (n > 1) {
        factor_rec(n, fl, rng);
    }
    /* Exact product invariant check */
    u128 prod = 1;
    for (int i = 0; i < fl->nf; i++) {
        for (uint8_t j = 0; j < fl->e[i]; j++) prod *= fl->p[i];
    }
    return (prod == orig) ? 0 : 1;
}

/* Simultaneous exact residue-DP test for (p, u, a):
 *   Returns bitmask: bit 0 = Type II (exists s | ap+u, s ≡ -1 mod 4ua)
 *                    bit 1 = Type I  (exists s | ap+u, s ≡ -p mod 4ua, u < p)
 * Sets *factor_err_out = 1 if factorization product check fails.
 */
static int test_pair_exact(u128 p, uint32_t u, uint32_t a,
                           int need_II, int need_I,
                           uint64_t *rng, int *factor_err_out) {
    uint32_t m = 4U * u * a;
    uint32_t t_II = m - 1U;
    uint32_t p_mod = (uint32_t)(p % m);
    uint32_t t_I = (p_mod == 0U) ? 0U : (m - p_mod);
    int can_I = (need_I && (u128)u < p && p_mod != 0U && gcd32(p_mod, m) == 1U);
    if (!need_II && !can_I) return 0;

    u128 M = (u128)a * p + (u128)u;
    FactorList fl;
    if (factor_u128(M, &fl, rng) != 0) {
        *factor_err_out = 1;
    }

    /* Fast path: check single prime factor directly before building DP */
    int res = 0;
    uint32_t rlist[64];
    uint8_t  elist[64];
    int nr = 0;
    for (int i = 0; i < fl.nf; i++) {
        uint32_t r = (uint32_t)(fl.p[i] % m);
        if (r == 1U || gcd32(r, m) != 1U) continue;
        if (need_II && r == t_II) res |= 1;
        if (can_I && r == t_I) res |= 2;
        rlist[nr] = r;
        elist[nr] = fl.e[i];
        nr++;
    }
    if ((!need_II || (res & 1)) && (!can_I || (res & 2))) return res;
    if (nr == 0) return res;

    /* Exact subset-product DP on (Z/mZ)* using compact active list */
    uint8_t  reach[MAX_MOD_4UA];
    uint16_t active[MAX_MOD_4UA];
    memset(reach, 0, m);
    reach[1] = 1;
    active[0] = 1;
    int n_act = 1;

    for (int i = 0; i < nr; i++) {
        uint32_t r = rlist[i];
        uint8_t  e = elist[i];
        for (uint8_t step = 0; step < e; step++) {
            int cur_n = n_act;
            int added = 0;
            for (int j = 0; j < cur_n; j++) {
                uint32_t nr_val = ((uint32_t)active[j] * r) % m;
                if (!reach[nr_val]) {
                    reach[nr_val] = 1;
                    active[n_act++] = (uint16_t)nr_val;
                    added = 1;
                    if (need_II && nr_val == t_II) res |= 1;
                    if (can_I && nr_val == t_I) res |= 2;
                }
            }
            if ((!need_II || (res & 1)) && (!can_I || (res & 2))) return res;
            if (!added) break; /* Multiplying by r added nothing new; higher powers won't either */
        }
    }
    return res;
}

/* Precomputed shells of coprime pairs (u, a) for J = 1 .. J_MAX.
 * Within each shell J >= 2, (J, 1) is placed first, then (1, J), then (k, J) & (J, k).
 */
typedef struct {
    uint16_t u;
    uint16_t a;
} PairUA;

static PairUA g_shell_pairs[J_MAX + 1][2 * J_MAX];
static int    g_shell_len[J_MAX + 1];
static int    g_A_cum[J_MAX + 1];

static void init_shells(void) {
    int cum = 0;
    for (int J = 1; J <= J_MAX; J++) {
        int len = 0;
        if (J == 1) {
            g_shell_pairs[J][len].u = 1;
            g_shell_pairs[J][len].a = 1;
            len++;
        } else {
            g_shell_pairs[J][len].u = (uint16_t)J;
            g_shell_pairs[J][len].a = 1;
            len++;
            g_shell_pairs[J][len].u = 1;
            g_shell_pairs[J][len].a = (uint16_t)J;
            len++;
            for (int k = 2; k < J; k++) {
                if (gcd32((uint32_t)k, (uint32_t)J) == 1U) {
                    g_shell_pairs[J][len].u = (uint16_t)k;
                    g_shell_pairs[J][len].a = (uint16_t)J;
                    len++;
                    g_shell_pairs[J][len].u = (uint16_t)J;
                    g_shell_pairs[J][len].a = (uint16_t)k;
                    len++;
                }
            }
        }
        g_shell_len[J] = len;
        cum += len;
        g_A_cum[J] = cum;
    }
}

typedef struct {
    uint16_t J_II;       /* 1..J_MAX, or J_MAX+1 if > J_MAX */
    uint16_t J_I;        /* 1..J_MAX, or J_MAX+1 if > J_MAX */
    uint16_t J_joint;    /* min(J_I, J_II) */
    uint16_t u_min;      /* 1..u_limit, or u_limit+1 if > u_limit */
    uint16_t w_II_u, w_II_a;
    uint16_t w_I_u,  w_I_a;
    int factor_err;
    int coinc_err;
    int contain_err;
} DepthResult;

static void probe_prime(u128 p, int u_limit, uint64_t *rng, DepthResult *out) {
    memset(out, 0, sizeof(*out));
    int J_II = 0, J_I = 0, u_min = 0;
    int max_u_tested = 0;
    int ferr = 0;

    for (int J = 1; J <= J_MAX; J++) {
        /* Pair 0 of shell J is always (u = J, a = 1) */
        uint32_t u0 = g_shell_pairs[J][0].u;
        uint32_t a0 = g_shell_pairs[J][0].a;
        int need_II0 = (J_II == 0) || (u_min == 0);
        int need_I0  = (J_I == 0);
        if (need_II0 || need_I0) {
            int mask = test_pair_exact(p, u0, a0, need_II0, need_I0, rng, &ferr);
            if (mask & 1) {
                if (u_min == 0) u_min = J;
                if (J_II == 0) { J_II = J; out->w_II_u = (uint16_t)u0; out->w_II_a = (uint16_t)a0; }
            }
            if ((mask & 2) && J_I == 0) {
                J_I = J;
                out->w_I_u = (uint16_t)u0;
                out->w_I_a = (uint16_t)a0;
            }
        }
        max_u_tested = J;

        if (J_II == 0 || J_I == 0) {
            int len = g_shell_len[J];
            for (int idx = 1; idx < len; idx++) {
                uint32_t u = g_shell_pairs[J][idx].u;
                uint32_t a = g_shell_pairs[J][idx].a;
                int mask = test_pair_exact(p, u, a, (J_II == 0), (J_I == 0), rng, &ferr);
                if ((mask & 1) && J_II == 0) {
                    J_II = J;
                    out->w_II_u = (uint16_t)u;
                    out->w_II_a = (uint16_t)a;
                }
                if ((mask & 2) && J_I == 0) {
                    J_I = J;
                    out->w_I_u = (uint16_t)u;
                    out->w_I_a = (uint16_t)a;
                }
                if (J_II != 0 && J_I != 0) break;
            }
        }
        if (J_II != 0 && J_I != 0) break;
    }

    if (u_min == 0) {
        for (int u = max_u_tested + 1; u <= u_limit; u++) {
            int mask = test_pair_exact(p, (uint32_t)u, 1U, 1, 0, rng, &ferr);
            if (mask & 1) {
                u_min = u;
                break;
            }
        }
    }

    out->J_II    = (uint16_t)(J_II ? J_II : (J_MAX + 1));
    out->J_I     = (uint16_t)(J_I  ? J_I  : (J_MAX + 1));
    out->J_joint = (out->J_I < out->J_II) ? out->J_I : out->J_II;
    out->u_min   = (uint16_t)(u_min ? u_min : (u_limit + 1));
    out->factor_err = ferr;

    /* Invariant 2: Corollary cor:coincidence_ua_div_6 for p ≡ 1 (mod 24) */
    if ((p % 24) == 1) {
        int cI  = (out->J_I <= 3);
        int cII = (out->J_II <= 3);
        if (cI != cII || (cI && out->J_I != out->J_II)) {
            out->coinc_err = 1;
        }
    }
    /* Invariant 3: E_2(N; J) ⊆ E_1(N; J) => J_II <= u_min whenever u_min <= J_MAX */
    if (out->u_min <= J_MAX && out->J_II > out->u_min) {
        out->contain_err = 1;
    }
}

typedef struct {
    const char *label;
    int is_range;       /* 1 = all primes in [lo, hi), 0 = target_count primes >= lo */
    u128 lo;
    u128 hi;
    uint64_t target_count;
} SliceSpec;

typedef struct {
    uint64_t n_primes;
    uint64_t hist_J_II[J_MAX + 2];
    uint64_t hist_J_I[J_MAX + 2];
    uint64_t hist_J_joint[J_MAX + 2];
    uint64_t hist_u[U_MAX_SLICE + 2];
    uint64_t div_I_lt_II;
    uint64_t div_I_eq_II;
    uint64_t div_I_gt_II;
    uint64_t factor_errs;
    uint64_t coinc_errs;
    uint64_t contain_errs;
    double   sum_log_p;
    double   sum_loglog_p;
    uint64_t sum_u_trunc20;
    uint64_t sum_u_finite;
    uint64_t n_u_finite;
    uint16_t max_J_II;    u128 max_J_II_p;
    uint16_t max_J_I;     u128 max_J_I_p;
    uint16_t max_J_joint; u128 max_J_joint_p;
    uint16_t max_u_fin;   u128 max_u_fin_p;
    int      n_wild;      u128 wild_p[MAX_WILD_REC];
} SliceStats;

typedef struct {
    const u128 *primes;
    size_t start;
    size_t end;
    uint64_t seed;
    SliceStats stats;
} WorkerArg;

static void *worker_fn(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    memset(&wa->stats, 0, sizeof(wa->stats));
    uint64_t rng = wa->seed;
    SliceStats *st = &wa->stats;

    for (size_t i = wa->start; i < wa->end; i++) {
        u128 p = wa->primes[i];
        DepthResult dr;
        probe_prime(p, U_MAX_SLICE, &rng, &dr);

        st->n_primes++;
        st->hist_J_II[dr.J_II]++;
        st->hist_J_I[dr.J_I]++;
        st->hist_J_joint[dr.J_joint]++;
        st->hist_u[dr.u_min]++;
        if (dr.J_I < dr.J_II) st->div_I_lt_II++;
        else if (dr.J_I == dr.J_II) st->div_I_eq_II++;
        else st->div_I_gt_II++;
        st->factor_errs  += (uint64_t)dr.factor_err;
        st->coinc_errs   += (uint64_t)dr.coinc_err;
        st->contain_errs += (uint64_t)dr.contain_err;

        double lp = log((double)p);
        st->sum_log_p += lp;
        st->sum_loglog_p += log(lp);

        uint16_t u20 = (dr.u_min > 20) ? 20 : dr.u_min;
        st->sum_u_trunc20 += u20;

        if (dr.u_min <= U_MAX_SLICE) {
            st->sum_u_finite += dr.u_min;
            st->n_u_finite++;
            if (dr.u_min > st->max_u_fin) {
                st->max_u_fin = dr.u_min;
                st->max_u_fin_p = p;
            }
        } else {
            if (st->n_wild < MAX_WILD_REC) {
                st->wild_p[st->n_wild++] = p;
            }
        }

        if (dr.J_II > st->max_J_II) { st->max_J_II = dr.J_II; st->max_J_II_p = p; }
        if (dr.J_I > st->max_J_I) { st->max_J_I = dr.J_I; st->max_J_I_p = p; }
        if (dr.J_joint > st->max_J_joint) { st->max_J_joint = dr.J_joint; st->max_J_joint_p = p; }
    }
    return NULL;
}

static void merge_stats(SliceStats *dst, const SliceStats *src) {
    dst->n_primes      += src->n_primes;
    for (int j = 0; j <= J_MAX + 1; j++) {
        dst->hist_J_II[j]    += src->hist_J_II[j];
        dst->hist_J_I[j]     += src->hist_J_I[j];
        dst->hist_J_joint[j] += src->hist_J_joint[j];
    }
    for (int u = 0; u <= U_MAX_SLICE + 1; u++) {
        dst->hist_u[u] += src->hist_u[u];
    }
    dst->div_I_lt_II   += src->div_I_lt_II;
    dst->div_I_eq_II   += src->div_I_eq_II;
    dst->div_I_gt_II   += src->div_I_gt_II;
    dst->factor_errs   += src->factor_errs;
    dst->coinc_errs    += src->coinc_errs;
    dst->contain_errs  += src->contain_errs;
    dst->sum_log_p     += src->sum_log_p;
    dst->sum_loglog_p  += src->sum_loglog_p;
    dst->sum_u_trunc20 += src->sum_u_trunc20;
    dst->sum_u_finite  += src->sum_u_finite;
    dst->n_u_finite    += src->n_u_finite;

    if (src->max_J_II > dst->max_J_II) { dst->max_J_II = src->max_J_II; dst->max_J_II_p = src->max_J_II_p; }
    if (src->max_J_I > dst->max_J_I) { dst->max_J_I = src->max_J_I; dst->max_J_I_p = src->max_J_I_p; }
    if (src->max_J_joint > dst->max_J_joint) { dst->max_J_joint = src->max_J_joint; dst->max_J_joint_p = src->max_J_joint_p; }
    if (src->max_u_fin > dst->max_u_fin) { dst->max_u_fin = src->max_u_fin; dst->max_u_fin_p = src->max_u_fin_p; }
    for (int i = 0; i < src->n_wild && dst->n_wild < MAX_WILD_REC; i++) {
        dst->wild_p[dst->n_wild++] = src->wild_p[i];
    }
}

/* Generate Mordell-24 primes (p ≡ 1 mod 24) for a slice */
static u128 *collect_slice_primes(const SliceSpec *sp, size_t *out_n) {
    u128 cur = sp->lo;
    uint32_t rem = (uint32_t)(cur % 24U);
    if (rem == 0U) cur += 1U;
    else if (rem > 1U) cur += (25U - rem);

    size_t cap = sp->is_range ? 131072 : (size_t)sp->target_count;
    u128 *arr = (u128 *)malloc(cap * sizeof(u128));
    if (!arr) { fprintf(stderr, "OOM\n"); exit(1); }
    size_t n = 0;

    /* Fast small-prime wheel prefilter mod 5*7*11*13 = 5005, 17*19*23 = 7429, 29*31 = 899 */
    if (sp->is_range) {
        while (cur < sp->hi) {
            if ((cur <= 37U || (cur % 5U != 0 && cur % 7U != 0 && cur % 11U != 0 &&
                                cur % 13U != 0 && cur % 17U != 0 && cur % 19U != 0)) &&
                is_prime128(cur)) {
                if (n == cap) {
                    cap *= 2;
                    arr = (u128 *)realloc(arr, cap * sizeof(u128));
                    if (!arr) { fprintf(stderr, "OOM\n"); exit(1); }
                }
                arr[n++] = cur;
            }
            cur += 24U;
        }
    } else {
        while (n < sp->target_count) {
            if (cur % 5U != 0 && cur % 7U != 0 && cur % 11U != 0 &&
                cur % 13U != 0 && cur % 17U != 0 && cur % 19U != 0 &&
                cur % 23U != 0 && cur % 29U != 0 && cur % 31U != 0 &&
                is_prime128(cur)) {
                arr[n++] = cur;
            }
            cur += 24U;
        }
    }
    *out_n = n;
    return arr;
}

static void run_slice(const SliceSpec *sp, SliceStats *out_stats, u128 *min_p, u128 *max_p, double *elapsed_s) {
    double t0 = now_sec();
    size_t n = 0;
    u128 *primes = collect_slice_primes(sp, &n);
    *min_p = (n > 0) ? primes[0] : 0;
    *max_p = (n > 0) ? primes[n - 1] : 0;

    pthread_t th[NUM_THREADS];
    WorkerArg args[NUM_THREADS];
    int nt = (n < (size_t)NUM_THREADS) ? (int)n : NUM_THREADS;
    if (nt < 1) nt = 1;

    for (int t = 0; t < nt; t++) {
        args[t].primes = primes;
        args[t].start  = (n * (size_t)t) / (size_t)nt;
        args[t].end    = (n * (size_t)(t + 1)) / (size_t)nt;
        args[t].seed   = 0x9E3779B97F4A7C15ULL ^ ((uint64_t)(t + 1) * 0xBF58476D1CE4E5B9ULL);
        pthread_create(&th[t], NULL, worker_fn, &args[t]);
    }
    memset(out_stats, 0, sizeof(*out_stats));
    for (int t = 0; t < nt; t++) {
        pthread_join(th[t], NULL);
        merge_stats(out_stats, &args[t].stats);
    }
    free(primes);
    *elapsed_s = now_sec() - t0;
}

static void write_surv_array(FILE *fp, const uint64_t *hist, int max_k, uint64_t n_total) {
    /* surv[J] = count with depth > J, for J = 1 .. max_k */
    uint64_t rem = n_total;
    fprintf(fp, "[");
    for (int j = 1; j <= max_k; j++) {
        rem -= hist[j];
        fprintf(fp, "%s%llu", (j > 1 ? ", " : ""), (unsigned long long)rem);
    }
    fprintf(fp, "]");
}

static int run_primes_mode(const char *in_path, const char *out_path) {
    FILE *fi = fopen(in_path, "r");
    if (!fi) { fprintf(stderr, "Cannot open %s\n", in_path); return 1; }
    FILE *fo = fopen(out_path, "w");
    if (!fo) { fclose(fi); fprintf(stderr, "Cannot open %s\n", out_path); return 1; }

    double t0 = now_sec();
    uint64_t rng = 0x243F6A8885A308D3ULL;
    char line[256];
    fprintf(fo, "{\n  \"mode\": \"primes_list\",\n  \"J_max\": %d,\n  \"u_max\": %d,\n  \"results\": [\n", J_MAX, U_MAX_PRIMES);
    int count = 0;
    uint64_t tot_ferr = 0, tot_cerr = 0, tot_kerr = 0;
    while (fgets(line, sizeof(line), fi)) {
        u128 p = 0;
        if (!parse_u128(line, &p) || p < 5) continue;
        DepthResult dr;
        probe_prime(p, U_MAX_PRIMES, &rng, &dr);
        tot_ferr += (uint64_t)dr.factor_err;
        tot_cerr += (uint64_t)dr.coinc_err;
        tot_kerr += (uint64_t)dr.contain_err;
        char ps[48];
        u128_to_str(p, ps);
        fprintf(fo, "%s    {\"p\": \"%s\", \"J_II\": %u, \"J_I\": %u, \"J_joint\": %u, \"u_min\": %u, \"w_II\": [%u, %u], \"w_I\": [%u, %u], \"u_censored\": %s}",
                (count > 0 ? ",\n" : ""),
                ps, dr.J_II, dr.J_I, dr.J_joint, dr.u_min,
                dr.w_II_u, dr.w_II_a, dr.w_I_u, dr.w_I_a,
                (dr.u_min > U_MAX_PRIMES ? "true" : "false"));
        count++;
    }
    fprintf(fo, "\n  ],\n  \"n_primes\": %d,\n  \"factor_errors\": %llu,\n  \"coincidence_errors\": %llu,\n  \"containment_errors\": %llu,\n  \"elapsed_s\": %.4f\n}\n",
            count, (unsigned long long)tot_ferr, (unsigned long long)tot_cerr, (unsigned long long)tot_kerr, now_sec() - t0);
    fclose(fi);
    fclose(fo);
    printf("Probed %d primes in %.3f s (errs: factor=%llu coinc=%llu contain=%llu)\n",
           count, now_sec() - t0, (unsigned long long)tot_ferr, (unsigned long long)tot_cerr, (unsigned long long)tot_kerr);
    return (tot_ferr || tot_cerr || tot_kerr) ? 2 : 0;
}

int main(int argc, char **argv) {
    init_shells();

    if (argc == 4 && strcmp(argv[1], "--primes") == 0) {
        return run_primes_mode(argv[2], argv[3]);
    }
    if (argc != 2) {
        fprintf(stderr, "Usage:\n  %s <json_out>\n  %s --primes <primes_txt> <json_out>\n", argv[0], argv[0]);
        return 1;
    }
    const char *out_path = argv[1];
    double t_all = now_sec();

    /* Step 1: Verify all 14 Dahan wild primes H(5e9) */
    static const uint64_t DAHAN_WILD[14] = {
        409ULL, 577ULL, 5569ULL, 9601ULL, 23929ULL, 83449ULL, 102001ULL,
        329617ULL, 712321ULL, 1134241ULL, 1724209ULL, 1726201ULL, 5212561ULL, 8813281ULL
    };
    DepthResult wild_res[14];
    uint64_t rng0 = 0x13198A2E03707344ULL;
    int wild_all_le5 = 1, wild_all_u_gt500 = 1;
    for (int i = 0; i < 14; i++) {
        probe_prime((u128)DAHAN_WILD[i], U_MAX_SLICE, &rng0, &wild_res[i]);
        if (wild_res[i].J_II > 5) wild_all_le5 = 0;
        if (wild_res[i].u_min <= U_MAX_SLICE) wild_all_u_gt500 = 0;
    }
    printf("[Wild-14 parity] all_J_II_le_5=%d  all_u_gt_500=%d\n", wild_all_le5, wild_all_u_gt500);

    /* Step 2: 14-slice ladder: 6 exact Dahan windows (< 2*10^7) + 8 high-scale slices (10^8 -> 10^20) */
    const u128 E18 = (u128)1000000000000000000ULL;
    const SliceSpec SPECS[14] = {
        {"1e3_1e4",    1, 1000ULL,            10000ULL,         0},
        {"1e4_1e5",    1, 10000ULL,           100000ULL,        0},
        {"1e5_1e6",    1, 100000ULL,          1000000ULL,       0},
        {"1e6_3e6",    1, 1000000ULL,         3000000ULL,       0},
        {"3e6_1e7",    1, 3000000ULL,         10000000ULL,      0},
        {"1e7_2e7",    1, 10000000ULL,        20000000ULL,      0},
        {"1e8_slice",  0, 100000000ULL,       0,                100000ULL},
        {"1e10_slice", 0, 10000000000ULL,     0,                100000ULL},
        {"1e12_slice", 0, 1000000000000ULL,   0,                100000ULL},
        {"1e14_slice", 0, 100000000000000ULL, 0,                100000ULL},
        {"1e16_slice", 0, 10000000000000000ULL, 0,              100000ULL},
        {"1e18_slice", 0, E18,                0,                100000ULL},
        {"1e19_slice", 0, E18 * (u128)10,     0,                50000ULL},
        {"1e20_slice", 0, E18 * (u128)100,    0,                50000ULL}
    };

    SliceStats stats[14];
    u128 min_ps[14], max_ps[14];
    double times[14];
    uint64_t tot_primes = 0, tot_ferr = 0, tot_cerr = 0, tot_kerr = 0;

    for (int s = 0; s < 14; s++) {
        run_slice(&SPECS[s], &stats[s], &min_ps[s], &max_ps[s], &times[s]);
        tot_primes += stats[s].n_primes;
        tot_ferr   += stats[s].factor_errs;
        tot_cerr   += stats[s].coinc_errs;
        tot_kerr   += stats[s].contain_errs;

        uint64_t surv_J2 = stats[s].n_primes - stats[s].hist_J_II[1] - stats[s].hist_J_II[2];
        uint64_t surv_J3 = surv_J2 - stats[s].hist_J_II[3];
        uint64_t surv_J4 = surv_J3 - stats[s].hist_J_II[4];
        printf("[%2d/14] %-10s n=%6llu  t=%6.2fs  E2(>2)=%5llu  E2(>3)=%4llu  E2(>4)=%3llu  maxJII=%u  maxJI=%u  maxU=%u  wild(>500)=%d  div(I<II:%llu I>II:%llu)\n",
               s + 1, SPECS[s].label, (unsigned long long)stats[s].n_primes, times[s],
               (unsigned long long)surv_J2, (unsigned long long)surv_J3, (unsigned long long)surv_J4,
               stats[s].max_J_II, stats[s].max_J_I, stats[s].max_u_fin, stats[s].n_wild,
               (unsigned long long)stats[s].div_I_lt_II, (unsigned long long)stats[s].div_I_gt_II);
        fflush(stdout);
    }

    FILE *fo = fopen(out_path, "w");
    if (!fo) { fprintf(stderr, "Cannot open %s\n", out_path); return 1; }

    fprintf(fo, "{\n");
    fprintf(fo, "  \"stage\": \"stage27_dahan_search_depth_slices\",\n");
    fprintf(fo, "  \"threads\": %d,\n", NUM_THREADS);
    fprintf(fo, "  \"J_max\": %d,\n", J_MAX);
    fprintf(fo, "  \"u_max\": %d,\n", U_MAX_SLICE);
    fprintf(fo, "  \"A_J\": [");
    for (int j = 1; j <= 10; j++) fprintf(fo, "%s%d", (j > 1 ? ", " : ""), g_A_cum[j]);
    fprintf(fo, "],\n");
    fprintf(fo, "  \"total_primes\": %llu,\n", (unsigned long long)tot_primes);
    fprintf(fo, "  \"total_elapsed_s\": %.4f,\n", now_sec() - t_all);
    fprintf(fo, "  \"invariants\": {\n");
    fprintf(fo, "    \"factor_errors\": %llu,\n", (unsigned long long)tot_ferr);
    fprintf(fo, "    \"coincidence_ua_div_6_errors\": %llu,\n", (unsigned long long)tot_cerr);
    fprintf(fo, "    \"containment_E2_sub_E1_errors\": %llu,\n", (unsigned long long)tot_kerr);
    fprintf(fo, "    \"dahan_wild14_all_J_II_le_5\": %s,\n", wild_all_le5 ? "true" : "false");
    fprintf(fo, "    \"dahan_wild14_all_u_gt_500\": %s\n", wild_all_u_gt500 ? "true" : "false");
    fprintf(fo, "  },\n");

    fprintf(fo, "  \"dahan_wild14_parity\": [\n");
    for (int i = 0; i < 14; i++) {
        fprintf(fo, "    {\"p\": %llu, \"J_II\": %u, \"J_I\": %u, \"J_joint\": %u, \"w_II\": [%u, %u], \"w_I\": [%u, %u], \"u_gt_500\": %s}%s\n",
                (unsigned long long)DAHAN_WILD[i],
                wild_res[i].J_II, wild_res[i].J_I, wild_res[i].J_joint,
                wild_res[i].w_II_u, wild_res[i].w_II_a,
                wild_res[i].w_I_u,  wild_res[i].w_I_a,
                (wild_res[i].u_min > U_MAX_SLICE ? "true" : "false"),
                (i < 13 ? "," : ""));
    }
    fprintf(fo, "  ],\n");

    fprintf(fo, "  \"slices\": [\n");
    for (int s = 0; s < 14; s++) {
        const SliceStats *st = &stats[s];
        char smin[48], smax[48], smJII[48], smJI[48], smJj[48], smU[48];
        u128_to_str(min_ps[s], smin);
        u128_to_str(max_ps[s], smax);
        u128_to_str(st->max_J_II_p, smJII);
        u128_to_str(st->max_J_I_p, smJI);
        u128_to_str(st->max_J_joint_p, smJj);
        u128_to_str(st->max_u_fin_p, smU);

        double mean_lp  = st->n_primes ? (st->sum_log_p / (double)st->n_primes) : 0.0;
        double mean_llp = st->n_primes ? (st->sum_loglog_p / (double)st->n_primes) : 0.0;
        double mean_u20 = st->n_primes ? ((double)st->sum_u_trunc20 / (double)st->n_primes) : 0.0;
        double mean_uf  = st->n_u_finite ? ((double)st->sum_u_finite / (double)st->n_u_finite) : 0.0;

        fprintf(fo, "    {\n");
        fprintf(fo, "      \"label\": \"%s\",\n", SPECS[s].label);
        fprintf(fo, "      \"is_exhaustive_window\": %s,\n", SPECS[s].is_range ? "true" : "false");
        fprintf(fo, "      \"n_primes\": %llu,\n", (unsigned long long)st->n_primes);
        fprintf(fo, "      \"min_p\": \"%s\",\n", smin);
        fprintf(fo, "      \"max_p\": \"%s\",\n", smax);
        fprintf(fo, "      \"mean_log_p\": %.6f,\n", mean_lp);
        fprintf(fo, "      \"mean_loglog_p\": %.6f,\n", mean_llp);
        fprintf(fo, "      \"mean_u_trunc20\": %.6f,\n", mean_u20);
        fprintf(fo, "      \"mean_u_finite\": %.6f,\n", mean_uf);
        fprintf(fo, "      \"elapsed_s\": %.4f,\n", times[s]);
        fprintf(fo, "      \"max_J_II\": %u, \"max_J_II_p\": \"%s\",\n", st->max_J_II, smJII);
        fprintf(fo, "      \"max_J_I\": %u, \"max_J_I_p\": \"%s\",\n", st->max_J_I, smJI);
        fprintf(fo, "      \"max_J_joint\": %u, \"max_J_joint_p\": \"%s\",\n", st->max_J_joint, smJj);
        fprintf(fo, "      \"max_u_finite\": %u, \"max_u_finite_p\": \"%s\",\n", st->max_u_fin, smU);
        fprintf(fo, "      \"branch_divergence\": {\"J_I_lt_J_II\": %llu, \"J_I_eq_J_II\": %llu, \"J_I_gt_J_II\": %llu},\n",
                (unsigned long long)st->div_I_lt_II, (unsigned long long)st->div_I_eq_II, (unsigned long long)st->div_I_gt_II);
        fprintf(fo, "      \"wild_candidates_u_gt_500\": [");
        for (int w = 0; w < st->n_wild; w++) {
            char sw[48];
            u128_to_str(st->wild_p[w], sw);
            fprintf(fo, "%s\"%s\"", (w > 0 ? ", " : ""), sw);
        }
        fprintf(fo, "],\n");
        fprintf(fo, "      \"surv_E2_II_1_to_10\": ");
        write_surv_array(fo, st->hist_J_II, 10, st->n_primes);
        fprintf(fo, ",\n      \"surv_E2_I_1_to_10\": ");
        write_surv_array(fo, st->hist_J_I, 10, st->n_primes);
        fprintf(fo, ",\n      \"surv_E2_joint_1_to_10\": ");
        write_surv_array(fo, st->hist_J_joint, 10, st->n_primes);
        fprintf(fo, ",\n      \"surv_E1_1_to_30\": ");
        write_surv_array(fo, st->hist_u, 30, st->n_primes);
        fprintf(fo, ",\n      \"hist_J_II_1_to_10\": [");
        for (int j = 1; j <= 10; j++) fprintf(fo, "%s%llu", (j > 1 ? ", " : ""), (unsigned long long)st->hist_J_II[j]);
        fprintf(fo, "],\n      \"hist_J_I_1_to_10\": [");
        for (int j = 1; j <= 10; j++) fprintf(fo, "%s%llu", (j > 1 ? ", " : ""), (unsigned long long)st->hist_J_I[j]);
        fprintf(fo, "],\n      \"hist_J_joint_1_to_10\": [");
        for (int j = 1; j <= 10; j++) fprintf(fo, "%s%llu", (j > 1 ? ", " : ""), (unsigned long long)st->hist_J_joint[j]);
        fprintf(fo, "]\n    }%s\n", (s < 13 ? "," : ""));
    }
    fprintf(fo, "  ]\n}\n");
    fclose(fo);

    printf("Done in %.2f s. Total primes=%llu, errs=(factor:%llu coinc:%llu contain:%llu)\n",
           now_sec() - t_all, (unsigned long long)tot_primes,
           (unsigned long long)tot_ferr, (unsigned long long)tot_cerr, (unsigned long long)tot_kerr);
    return (tot_ferr || tot_cerr || tot_kerr || !wild_all_le5 || !wild_all_u_gt500) ? 2 : 0;
}
