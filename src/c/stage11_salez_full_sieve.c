/* Stage 11: Full Expanded Salez Filter + AVX2-Vectorizable L1 Cyclic Template Sieve.
 *
 * Upgrades over Stage 5:
 *   1. Four L1-resident cyclic bitset templates covering ALL composite & filter hits
 *      for moduli in {11,13,17}, {19,23}, {29,31}, {37,41} (applied on ci >= 1,
 *      where p >= 4.4e8 >> max(min_p for mod <= 41); ci == 0 uses exact scalar loops).
 *      Replaces memset + all mod<=41 scalar loops with contiguous AVX2 memcpy / |=!
 *   2. Expanded verified filter families (mode=1):
 *      - Layer 1 (kind=1): Prime u <= FILTER_PRIME_LIMIT, u % 4 == 3 (Type II)
 *      - Layer 2A (kind=2 T2, kind=3 T1): a=1, b=q for ALL e = 3 (mod 4), 3 <= e <= 63
 *      - Layer 2B (kind=4 T2, kind=5 T1): a in {2,3,6}, b=q (sound on ALL 6 Mordell-840
 *          residues since every r840 == 1 (mod 24)):
 *            a=2: e == 7  (mod 8),  7  <= e <= 63, q == e-2 (mod e)
 *            a=3: e == 11 (mod 12), 11 <= e <= 59, q == e-3 (mod e)
 *            a=6: e == 23 (mod 24), 23 <= e <= 71, q == e-6 (mod e)
 *      - Layer 3B (kind=6): Composite u <= COMP_U_LIMIT, u % 4 == 3, gcd(u, 840) == 1
 *   3. Exact 128-bit pre-sieve self-test across ALL active filter kinds (1..6).
 *   4. Thread-accumulated timing breakdown: t_tmpl, t_scalar, t_mr_solve.
 *
 * Usage:
 *   stage11_salez_full_sieve.exe [N_max] [filter_prime_limit] [comp_u_limit] [mode] [json_out]
 *     mode=0: Stage-5 baseline rules + cyclic templates (parity check vs Stage 5)
 *     mode=1: Full expanded Salez rules + cyclic templates (default)
 */

#include "es_compat.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

#define MAX_PRIME_LIMIT 10000U
#ifndef CHUNK_K
#define CHUNK_K 524288ULL
#endif
#define CHUNK_WORDS (CHUNK_K / 64ULL)
#define NUM_THREADS 16
#define E_MAX 4000
#define MAX_FACTORS 32
#define MAX_DIVS 65536
#define TOP_K 20

static const uint32_t MORDELL_840[6] = {1, 121, 169, 289, 361, 529};
static const uint8_t L2_ES_BASE[6] = {3, 7, 11, 15, 19, 23};

static uint32_t g_filter_prime_limit = 4000U;
static uint32_t g_comp_u_limit = 0U;
static int g_mode = 1;

static uint32_t fprimes[2048];
static int n_fprimes = 0;
static uint8_t is_comp_tbl[MAX_PRIME_LIMIT + 1];

typedef struct {
    uint32_t mod;
    uint32_t rem;
    uint64_t min_p;
    uint32_t inv840_m;
    uint8_t  kind;   /* 1=L1 prime, 2=L2A T2, 3=L2A T1, 4=L2B T2, 5=L2B T1, 6=L3B comp u */
    uint8_t  a_val;  /* used for kind 2..5 */
    uint8_t  e_val;  /* used for kind 2..5 */
    uint32_t c, d;   /* used for kind 1, 6 */
} FilterRule;

static FilterRule *all_rules = NULL;
static int n_rules = 0;
static FilterRule *scalar_rules = NULL; /* mod > 41 (used on ci >= 1) */
static int n_scalar_rules = 0;

static int n_raw_by_kind[7];

static uint32_t comp_primes[32];
static uint32_t comp_inv840[32];
static int n_comp_primes = 0;
static uint32_t comp_scalar_primes[32]; /* q > 41 */
static uint32_t comp_scalar_inv840[32];
static int n_comp_scalar = 0;

/* Cyclic templates (periods in 64-bit words) */
#define P_A (11U * 13U * 17U)   /* 2431 words = 19.4 KB */
#define P_B (19U * 23U)         /*  437 words =  3.5 KB */
#define P_C (29U * 31U)         /*  899 words =  7.2 KB */
#define P_D (37U * 41U)         /* 1517 words = 12.1 KB */

static uint64_t tmplA[6][P_A];
static uint64_t tmplB[6][P_B];
static uint64_t tmplC[6][P_C];
static uint64_t tmplD[6][P_D];

static uint64_t g_work_total = 0;
static uint64_t g_work_done = 0;
static uint64_t g_next_pct = 20;
static struct timespec g_t0;

static inline double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void init_primes(uint32_t limit) {
    memset(is_comp_tbl, 0, sizeof(is_comp_tbl));
    is_comp_tbl[0] = is_comp_tbl[1] = 1;
    for (uint32_t i = 2; i <= MAX_PRIME_LIMIT; i++) {
        if (!is_comp_tbl[i]) {
            if (i <= limit) fprimes[n_fprimes++] = i;
            if ((uint64_t)i * i <= MAX_PRIME_LIMIT) {
                for (uint32_t j = i * i; j <= MAX_PRIME_LIMIT; j += i) is_comp_tbl[j] = 1;
            }
        }
    }
}

static inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t mod) {
    return (uint64_t)(((__uint128_t)a * b) % mod);
}

static uint64_t powmod64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1) res = mulmod64(res, base, mod);
        base = mulmod64(base, base, mod);
        exp >>= 1;
    }
    return res;
}

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static uint32_t modinv_ext(uint32_t a, uint32_t m) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)m, newr = (int64_t)(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (r != 1) return 0;
    if (t < 0) t += (int64_t)m;
    return (uint32_t)t;
}

static inline uint32_t modinv32(uint32_t a, uint32_t p) {
    return (uint32_t)powmod64(a % p, p - 2, p);
}

static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) {
        if (n == bases[i]) return 1;
        if (n % bases[i] == 0) return 0;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t a = bases[i];
        if (a >= n) break;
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

static uint64_t pollard_brent(uint64_t n, uint64_t c_seed) {
    if ((n & 1) == 0) return 2;
    uint64_t c = c_seed % (n - 1);
    if (c == 0) c = 1;
    uint64_t y = 2 % n, r = 1, q = 1, g = 1, x = 0, ys = 0;
    while (g == 1) {
        x = y;
        for (uint64_t i = 0; i < r; i++) y = (mulmod64(y, y, n) + c) % n;
        uint64_t k = 0;
        while (k < r && g == 1) {
            ys = y;
            uint64_t lim = (r - k < 128) ? (r - k) : 128;
            for (uint64_t i = 0; i < lim; i++) {
                y = (mulmod64(y, y, n) + c) % n;
                uint64_t diff = (x > y) ? (x - y) : (y - x);
                q = mulmod64(q, diff, n);
            }
            g = gcd64(q, n);
            k += lim;
        }
        r <<= 1;
    }
    if (g == n) {
        do {
            ys = (mulmod64(ys, ys, n) + c) % n;
            uint64_t diff = (x > ys) ? (x - ys) : (ys - x);
            g = gcd64(diff, n);
        } while (g == 1);
    }
    return g;
}

typedef struct { uint64_t p; int e; } Factor;

static void factor_rec(uint64_t n, uint64_t *out, int *cnt) {
    if (n <= 1) return;
    if (is_prime64(n)) { out[(*cnt)++] = n; return; }
    uint64_t d = n;
    for (uint64_t c = 1; d == n; c++) d = pollard_brent(n, c);
    factor_rec(d, out, cnt);
    factor_rec(n / d, out, cnt);
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t va = *(const uint64_t *)a, vb = *(const uint64_t *)b;
    return (va > vb) - (va < vb);
}

static int factor64(uint64_t n, Factor *facs) {
    uint64_t raw[64];
    int rcnt = 0;
    for (int i = 0; i < n_fprimes && fprimes[i] <= 1000; i++) {
        uint64_t sp = fprimes[i];
        if (sp * sp > n) break;
        while (n % sp == 0) { raw[rcnt++] = sp; n /= sp; }
    }
    if (n > 1) {
        if (n < 1000000ULL) raw[rcnt++] = n;
        else factor_rec(n, raw, &rcnt);
    }
    if (rcnt == 0) return 0;
    qsort(raw, (size_t)rcnt, sizeof(uint64_t), cmp_u64);
    int nfac = 0;
    for (int i = 0; i < rcnt; i++) {
        if (nfac > 0 && facs[nfac - 1].p == raw[i]) facs[nfac - 1].e++;
        else { facs[nfac].p = raw[i]; facs[nfac].e = 1; nfac++; }
    }
    return nfac;
}

static int cmp_rule_dedup(const void *a, const void *b) {
    const FilterRule *ra = (const FilterRule *)a, *rb = (const FilterRule *)b;
    if (ra->mod != rb->mod) return (ra->mod > rb->mod) - (ra->mod < rb->mod);
    if (ra->rem != rb->rem) return (ra->rem > rb->rem) - (ra->rem < rb->rem);
    if (ra->min_p != rb->min_p) return (ra->min_p > rb->min_p) - (ra->min_p < rb->min_p);
    return (ra->kind > rb->kind) - (ra->kind < rb->kind);
}

static int cmp_rule_by_mod(const void *a, const void *b) {
    const FilterRule *ra = (const FilterRule *)a, *rb = (const FilterRule *)b;
    if (ra->mod != rb->mod) return (ra->mod > rb->mod) - (ra->mod < rb->mod);
    return (ra->rem > rb->rem) - (ra->rem < rb->rem);
}

static inline int is_tmpl_mod(uint32_t m) {
    return (m == 11 || m == 13 || m == 17 || m == 19 || m == 23 || m == 29 || m == 31 || m == 37 || m == 41);
}

static void push_rule(FilterRule **arr, int *cnt, int *cap, FilterRule rl) {
    if (*cnt >= *cap) {
        *cap *= 2;
        *arr = (FilterRule *)realloc(*arr, (size_t)(*cap) * sizeof(FilterRule));
        if (!*arr) { fprintf(stderr, "OOM rules\n"); exit(1); }
    }
    (*arr)[(*cnt)++] = rl;
    n_raw_by_kind[rl.kind]++;
}

static void build_filters(void) {
    int cap = 32768;
    FilterRule *raw = (FilterRule *)malloc((size_t)cap * sizeof(FilterRule));
    int cnt = 0;
    memset(n_raw_by_kind, 0, sizeof(n_raw_by_kind));

    for (int i = 4; i < n_fprimes; i++) {
        uint32_t p = fprimes[i];
        uint32_t i840 = modinv32(840U % p, p);
        if (p <= 97) {
            comp_primes[n_comp_primes] = p;
            comp_inv840[n_comp_primes] = i840;
            n_comp_primes++;
            if (p > 41) {
                comp_scalar_primes[n_comp_scalar] = p;
                comp_scalar_inv840[n_comp_scalar] = i840;
                n_comp_scalar++;
            }
        }

        /* Layer 1: Prime u = 3 (mod 4) Type II */
        if (p % 4 == 3) {
            uint32_t u = p;
            uint32_t m = (u + 1) / 4;
            for (uint32_t prod = 1; prod <= m; prod++) {
                if (m % prod != 0) continue;
                for (uint32_t c = 1; c <= prod; c++) {
                    if (prod % c != 0) continue;
                    uint32_t d = prod / c;
                    uint32_t coef = (uint32_t)(((uint64_t)4 * d * c * c) % u);
                    uint32_t rem = (u - modinv32(coef, u)) % u;
                    uint64_t min_p = ((uint64_t)u * (4ULL * prod - 1ULL)) /
                                     (4ULL * (uint64_t)d * c * c) + 1ULL;
                    push_rule(&raw, &cnt, &cap, (FilterRule){u, rem, min_p, i840, 1, 0, 0, c, d});
                }
            }
        }

        /* Layer 2A: a=1, b=q */
        if (g_mode == 0) {
            for (int ei = 0; ei < 6; ei++) {
                uint8_t ev = L2_ES_BASE[ei];
                if (p % ev == (uint32_t)(ev - 1)) {
                    uint32_t rem2 = (p - (ev % p)) % p;
                    uint32_t rem1 = (p - modinv32(ev, p)) % p;
                    push_rule(&raw, &cnt, &cap, (FilterRule){p, rem2, 4ULL * p, i840, 2, 1, ev, 0, 0});
                    push_rule(&raw, &cnt, &cap, (FilterRule){p, rem1, 4ULL * p, i840, 3, 1, ev, 0, 0});
                }
            }
        } else {
            for (uint32_t ev = 3; ev <= 63; ev += 4) {
                if (p % ev == ev - 1) {
                    uint32_t rem2 = (p - (ev % p)) % p;
                    uint32_t rem1 = (p - modinv32(ev, p)) % p;
                    push_rule(&raw, &cnt, &cap, (FilterRule){p, rem2, 4ULL * p, i840, 2, 1, (uint8_t)ev, 0, 0});
                    push_rule(&raw, &cnt, &cap, (FilterRule){p, rem1, 4ULL * p, i840, 3, 1, (uint8_t)ev, 0, 0});
                }
            }
            /* Layer 2B: a=2 (e=7 mod 8), a=3 (e=11 mod 12), a=6 (e=23 mod 24) */
            static const struct { uint32_t a, e_start, e_step, e_max; } L2B[] = {
                {2, 7, 8, 63},
                {3, 11, 12, 59},
                {6, 23, 24, 71},
            };
            for (int ti = 0; ti < 3; ti++) {
                uint32_t av = L2B[ti].a;
                uint64_t mult4a = 4ULL * av;
                for (uint32_t ev = L2B[ti].e_start; ev <= L2B[ti].e_max; ev += L2B[ti].e_step) {
                    if (p % ev == ev - av) {
                        if (gcd64(ev, p) != 1) continue;
                        uint32_t rem2 = (p - (ev % p)) % p;
                        uint32_t rem1 = (p - modinv32(ev, p)) % p;
                        push_rule(&raw, &cnt, &cap, (FilterRule){p, rem2, mult4a * p, i840, 4, (uint8_t)av, (uint8_t)ev, 0, 0});
                        push_rule(&raw, &cnt, &cap, (FilterRule){p, rem1, mult4a * p, i840, 5, (uint8_t)av, (uint8_t)ev, 0, 0});
                    }
                }
            }
        }
    }

    /* Layer 3B: Composite u = 3 (mod 4), gcd(u, 840) == 1, u <= g_comp_u_limit */
    if (g_mode == 1 && g_comp_u_limit >= 143) {
        for (uint32_t u = 143; u <= g_comp_u_limit && u <= MAX_PRIME_LIMIT; u += 4) {
            if (u % 4 != 3) continue;
            if (!is_comp_tbl[u]) continue;
            if (gcd64(u, 840ULL) != 1) continue;
            uint32_t i840 = modinv_ext(840U % u, u);
            if (i840 == 0) continue;
            uint32_t m = (u + 1) / 4;
            for (uint32_t prod = 1; prod <= m; prod++) {
                if (m % prod != 0) continue;
                for (uint32_t c = 1; c <= prod; c++) {
                    if (prod % c != 0) continue;
                    uint32_t d = prod / c;
                    uint32_t coef = (uint32_t)(((uint64_t)4 * d * c * c) % u);
                    if (gcd64(coef, u) != 1) continue;
                    uint32_t invc = modinv_ext(coef, u);
                    if (invc == 0) continue;
                    uint32_t rem = (u - invc) % u;
                    uint64_t min_p = ((uint64_t)u * (4ULL * prod - 1ULL)) /
                                     (4ULL * (uint64_t)d * c * c) + 1ULL;
                    push_rule(&raw, &cnt, &cap, (FilterRule){u, rem, min_p, i840, 6, 0, 0, c, d});
                }
            }
        }
    }

    qsort(raw, (size_t)cnt, sizeof(FilterRule), cmp_rule_dedup);
    all_rules = (FilterRule *)malloc((size_t)cnt * sizeof(FilterRule));
    scalar_rules = (FilterRule *)malloc((size_t)cnt * sizeof(FilterRule));
    for (int i = 0; i < cnt; i++) {
        if (n_rules == 0 || raw[i].mod != all_rules[n_rules - 1].mod || raw[i].rem != all_rules[n_rules - 1].rem) {
            all_rules[n_rules++] = raw[i];
        }
    }
    free(raw);
    qsort(all_rules, (size_t)n_rules, sizeof(FilterRule), cmp_rule_by_mod);

    for (int i = 0; i < n_rules; i++) {
        if (!is_tmpl_mod(all_rules[i].mod)) {
            scalar_rules[n_scalar_rules++] = all_rules[i];
        }
    }
}

static void mark_period(uint64_t *tmpl, uint64_t period_words, uint32_t r840, uint32_t mod, uint32_t rem, uint32_t i840) {
    uint64_t n_bits = period_words * 64ULL;
    uint32_t diff = (rem + mod - (r840 % mod)) % mod;
    uint64_t j = ((uint64_t)diff * i840) % mod;
    for (; j < n_bits; j += mod) {
        tmpl[j >> 6] |= (1ULL << (j & 63));
    }
}

static void build_templates(void) {
    memset(tmplA, 0, sizeof(tmplA));
    memset(tmplB, 0, sizeof(tmplB));
    memset(tmplC, 0, sizeof(tmplC));
    memset(tmplD, 0, sizeof(tmplD));

    for (int ri = 0; ri < 6; ri++) {
        uint32_t r840 = MORDELL_840[ri];
        /* Composite prime multiples for mod <= 41 */
        for (int pi = 0; pi < n_comp_primes; pi++) {
            uint32_t q = comp_primes[pi], i840 = comp_inv840[pi];
            if (q == 11 || q == 13 || q == 17) mark_period(tmplA[ri], P_A, r840, q, 0, i840);
            else if (q == 19 || q == 23)       mark_period(tmplB[ri], P_B, r840, q, 0, i840);
            else if (q == 29 || q == 31)       mark_period(tmplC[ri], P_C, r840, q, 0, i840);
            else if (q == 37 || q == 41)       mark_period(tmplD[ri], P_D, r840, q, 0, i840);
        }
        /* Filter rules for mod <= 41 */
        for (int i = 0; i < n_rules; i++) {
            uint32_t m = all_rules[i].mod, rem = all_rules[i].rem, i840 = all_rules[i].inv840_m;
            if (m == 11 || m == 13 || m == 17) mark_period(tmplA[ri], P_A, r840, m, rem, i840);
            else if (m == 19 || m == 23)       mark_period(tmplB[ri], P_B, r840, m, rem, i840);
            else if (m == 29 || m == 31)       mark_period(tmplC[ri], P_C, r840, m, rem, i840);
            else if (m == 37 || m == 41)       mark_period(tmplD[ri], P_D, r840, m, rem, i840);
        }
    }
}

static inline void apply_tmpl_copy(uint64_t *dst, const uint64_t *src, uint32_t P, uint32_t pos, uint64_t n_words) {
    uint64_t w = 0;
    uint32_t p = pos;
    while (w < n_words) {
        uint64_t take = (uint64_t)(P - p);
        if (take > n_words - w) take = n_words - w;
        memcpy(dst + w, src + p, (size_t)take * sizeof(uint64_t));
        w += take;
        p = 0;
    }
}

static inline void apply_tmpl_or(uint64_t *dst, const uint64_t *src, uint32_t P, uint32_t pos, uint64_t n_words) {
    uint64_t w = 0;
    uint32_t p = pos;
    while (w < n_words) {
        uint64_t take = (uint64_t)(P - p);
        if (take > n_words - w) take = n_words - w;
        uint64_t *dptr = dst + w;
        const uint64_t *sptr = src + p;
        for (uint64_t t = 0; t < take; t++) dptr[t] |= sptr[t];
        w += take;
        p = 0;
    }
}

static int verify_single_rule(const FilterRule *rl) {
    uint64_t p = rl->min_p;
    if (p < 11) p = 11;
    /* Find a Mordell-840 prime >= min_p matching p == rem (mod mod) */
    uint64_t start = p;
    for (int ri = 0; ri < 6; ri++) {
        uint32_t r840 = MORDELL_840[ri];
        uint64_t k = (start > r840) ? ((start - r840 + 839ULL) / 840ULL) : 0;
        uint64_t base_mod = (k * 840ULL + r840) % rl->mod;
        uint32_t diff = (rl->rem + rl->mod - (uint32_t)base_mod) % rl->mod;
        uint64_t off = ((uint64_t)diff * rl->inv840_m) % rl->mod;
        p = (k + off) * 840ULL + r840;
        while (p < rl->min_p || !is_prime64(p)) p += (uint64_t)rl->mod * 840ULL;
        break;
    }

    if (rl->kind == 1 || rl->kind == 6) {
        uint64_t c = rl->c, d = rl->d, prod = c * d, M = 4ULL * prod;
        __uint128_t N = (__uint128_t)4 * d * c * c * p + 1;
        uint64_t u = rl->mod;
        if (N % u != 0 || (u + 1) % M != 0) return 0;
        __uint128_t v = N / u;
        if ((v + 1) % M != 0) return 0;
        __uint128_t a = (u + 1) / M, b = (v + 1) / M;
        if (a == 0 || b == 0) return 0;
        __uint128_t lhs = (__uint128_t)4 * a * b * d;
        if (lhs <= p) return 0;
        __uint128_t e = lhs - p;
        return ((a + b) % e == 0) && ((a + b) / e == c);
    } else if (rl->kind == 2 || rl->kind == 4) {
        uint64_t q = rl->mod, ev = rl->e_val, av = rl->a_val;
        uint64_t div4a = 4ULL * av;
        if ((p + ev) % div4a != 0) return 0;
        uint64_t K = (p + ev) / div4a;
        if (K % q != 0) return 0;
        uint64_t d = K / q;
        return (d > 0) && ((av + q) % ev == 0) &&
               ((__uint128_t)4 * av * q * d == (__uint128_t)p + ev);
    } else if (rl->kind == 3 || rl->kind == 5) {
        uint64_t q = rl->mod, ev = rl->e_val, av = rl->a_val;
        uint64_t div4a = 4ULL * av;
        if (((__uint128_t)p * ev + 1) % div4a != 0) return 0;
        uint64_t Me = (uint64_t)(((__uint128_t)p * ev + 1) / div4a);
        if (Me % q != 0) return 0;
        uint64_t d = Me / q;
        return (d > 0) && ((av + q) % ev == 0) &&
               ((__uint128_t)4 * av * q * d == (__uint128_t)p * ev + 1);
    }
    return 0;
}

static int run_filter_selftest(void) {
    int checked = 0;
    int per_kind[7] = {0};
    int cap_kind[7] = {0, 120, 80, 80, 80, 80, 120};
    for (int i = 0; i < n_rules; i++) {
        int k = all_rules[i].kind;
        if (per_kind[k] < cap_kind[k]) {
            if (!verify_single_rule(&all_rules[i])) {
                fprintf(stderr, "SELF-TEST FAILED kind=%d a=%d e=%d mod=%u rem=%u\n",
                        k, all_rules[i].a_val, all_rules[i].e_val, all_rules[i].mod, all_rules[i].rem);
                return 0;
            }
            per_kind[k]++;
            checked++;
        }
    }
    printf("  Self-test PASSED: %d/%d rules (k1=%d k2=%d k3=%d k4=%d k5=%d k6=%d)\n",
           checked, checked, per_kind[1], per_kind[2], per_kind[3], per_kind[4], per_kind[5], per_kind[6]);
    printf("  Rule counts: dedup=%d (tmpl_mod<=41=%d, scalar=%d) | raw[1..6]=%d,%d,%d,%d,%d,%d\n",
           n_rules, n_rules - n_scalar_rules, n_scalar_rules,
           n_raw_by_kind[1], n_raw_by_kind[2], n_raw_by_kind[3],
           n_raw_by_kind[4], n_raw_by_kind[5], n_raw_by_kind[6]);
    fflush(stdout);
    return 1;
}

typedef struct {
    uint64_t divs[MAX_DIVS];
    int head[E_MAX + 1];
    int next_node[MAX_DIVS];
} Scratch;

typedef struct { int e; uint64_t a, b, c, d; } Witness;

static int find_pair_mod_e(uint64_t M, int e, Scratch *sc, Witness *w) {
    Factor facs[MAX_FACTORS];
    int nfac = factor64(M, facs);
    int nd = 1;
    sc->divs[0] = 1;
    for (int i = 0; i < nfac; i++) {
        int cur = nd;
        uint64_t pp = 1;
        for (int k = 1; k <= facs[i].e; k++) {
            pp *= facs[i].p;
            for (int j = 0; j < cur; j++) {
                if (nd >= MAX_DIVS) break;
                sc->divs[nd++] = sc->divs[j] * pp;
            }
            if (nd >= MAX_DIVS) break;
        }
        if (nd >= MAX_DIVS) break;
    }
    for (int r = 0; r < e; r++) sc->head[r] = -1;
    for (int i = 0; i < nd; i++) {
        int r = (int)(sc->divs[i] % (uint64_t)e);
        sc->next_node[i] = sc->head[r];
        sc->head[r] = i;
    }
    for (int r = 0; r <= e / 2; r++) {
        int ia = sc->head[r];
        if (ia < 0) continue;
        int comp = (r == 0) ? 0 : (e - r);
        int ib0 = sc->head[comp];
        if (ib0 < 0) continue;
        for (int i = ia; i >= 0; i = sc->next_node[i]) {
            uint64_t a = sc->divs[i], q = M / a;
            int sj = (r == comp) ? i : ib0;
            for (int j = sj; j >= 0; j = sc->next_node[j]) {
                uint64_t b = sc->divs[j];
                if (b <= q && (q % b) == 0) {
                    uint64_t a0 = (a <= b) ? a : b, b0 = (a <= b) ? b : a;
                    w->e = e; w->a = a0; w->b = b0;
                    w->d = q / b; w->c = (a0 + b0) / (uint64_t)e;
                    return 1;
                }
            }
        }
    }
    return 0;
}

typedef struct {
    uint64_t p;
    int min_e;
    int type;
    Witness w;
} SurvivorRec;

static void insert_top(SurvivorRec *arr, int *cnt, const SurvivorRec *rec) {
    if (*cnt == TOP_K) {
        if (rec->min_e < arr[TOP_K - 1].min_e ||
            (rec->min_e == arr[TOP_K - 1].min_e && rec->p >= arr[TOP_K - 1].p)) return;
    }
    int pos = (*cnt < TOP_K) ? (*cnt)++ : (TOP_K - 1);
    arr[pos] = *rec;
    while (pos > 0) {
        if (arr[pos].min_e > arr[pos - 1].min_e ||
            (arr[pos].min_e == arr[pos - 1].min_e && arr[pos].p < arr[pos - 1].p)) {
            SurvivorRec t = arr[pos]; arr[pos] = arr[pos - 1]; arr[pos - 1] = t;
            pos--;
        } else break;
    }
}

typedef struct {
    int tid;
    uint64_t n_max;
    uint64_t total_k;
    uint64_t ci_start;
    uint64_t ci_end;
    uint64_t raw_cands;
    uint64_t surviving_primes;
    uint64_t unresolved;
    double t_tmpl;
    double t_scalar;
    double t_mr_solve;
    SurvivorRec top[TOP_K];
    int n_top;
} WorkerCtx;

static void *worker(void *arg) {
    WorkerCtx *ctx = (WorkerCtx *)arg;
    if (ctx->ci_start >= ctx->ci_end) return NULL;

    uint64_t *bits = (uint64_t *)es_aligned_malloc(CHUNK_WORDS * sizeof(uint64_t), 64);
    if (!bits) { fprintf(stderr, "OOM bits\n"); exit(1); }
    uint64_t *off_comp = (uint64_t *)malloc((size_t)n_comp_primes * sizeof(uint64_t));
    uint64_t *off_comp_sc = (uint64_t *)malloc((size_t)n_comp_scalar * sizeof(uint64_t));
    uint64_t *off_rule_all = (uint64_t *)malloc((size_t)n_rules * sizeof(uint64_t));
    uint64_t *off_rule_sc = (uint64_t *)malloc((size_t)n_scalar_rules * sizeof(uint64_t));
    Scratch *sc = (Scratch *)malloc(sizeof(Scratch));
    if (!bits || !off_comp || !off_comp_sc || !off_rule_all || !off_rule_sc || !sc) {
        fprintf(stderr, "OOM worker\n"); exit(1);
    }

    uint64_t local_done = 0;

    for (int ri = 0; ri < 6; ri++) {
        uint32_t r840 = MORDELL_840[ri];
        /* Precompute scalar offsets for mod > 41 starting at max(ci_start, 1) */
        uint64_t ci_sc_start = (ctx->ci_start == 0) ? 1 : ctx->ci_start;
        uint64_t k_sc_init = ci_sc_start * CHUNK_K;

        for (int pi = 0; pi < n_comp_scalar; pi++) {
            uint32_t q = comp_scalar_primes[pi];
            uint64_t base_mod = (k_sc_init * 840ULL + r840) % q;
            uint32_t diff = (q - (uint32_t)base_mod) % q;
            uint64_t off = ((uint64_t)diff * comp_scalar_inv840[pi]) % q;
            if ((k_sc_init + off) * 840ULL + r840 == q) off += q;
            off_comp_sc[pi] = off;
        }
        for (int i = 0; i < n_scalar_rules; i++) {
            const FilterRule *rl = &scalar_rules[i];
            uint32_t mod = rl->mod;
            uint64_t base_mod = (k_sc_init * 840ULL + r840) % mod;
            uint32_t diff = (rl->rem + mod - (uint32_t)base_mod) % mod;
            uint64_t off = ((uint64_t)diff * rl->inv840_m) % mod;
            uint64_t p_first = (k_sc_init + off) * 840ULL + r840;
            if (p_first < rl->min_p) {
                uint64_t need = rl->min_p - p_first;
                uint64_t step_p = (uint64_t)mod * 840ULL;
                off += ((need + step_p - 1ULL) / step_p) * mod;
            }
            off_rule_sc[i] = off;
        }

        uint32_t posA = (uint32_t)((ci_sc_start * CHUNK_WORDS) % P_A);
        uint32_t posB = (uint32_t)((ci_sc_start * CHUNK_WORDS) % P_B);
        uint32_t posC = (uint32_t)((ci_sc_start * CHUNK_WORDS) % P_C);
        uint32_t posD = (uint32_t)((ci_sc_start * CHUNK_WORDS) % P_D);

        for (uint64_t ci = ctx->ci_start; ci < ctx->ci_end; ci++) {
            uint64_t k0 = ci * CHUNK_K;
            uint64_t k_len = (k0 + CHUNK_K <= ctx->total_k) ? CHUNK_K : (ctx->total_k - k0);
            uint64_t n_words = (k_len + 63ULL) >> 6;

            if (ci == 0) {
                double t0 = now_sec();
                memset(bits, 0, CHUNK_WORDS * sizeof(uint64_t));
                if (r840 <= 7) bits[0] |= 1ULL;
                for (int pi = 0; pi < n_comp_primes; pi++) {
                    uint32_t q = comp_primes[pi];
                    uint64_t base_mod = r840 % q;
                    uint32_t diff = (q - (uint32_t)base_mod) % q;
                    uint64_t j = ((uint64_t)diff * comp_inv840[pi]) % q;
                    if (j * 840ULL + r840 == q) j += q;
                    for (; j < k_len; j += q) bits[j >> 6] |= (1ULL << (j & 63));
                }
                for (int i = 0; i < n_rules; i++) {
                    const FilterRule *rl = &all_rules[i];
                    uint32_t mod = rl->mod;
                    uint64_t base_mod = r840 % mod;
                    uint32_t diff = (rl->rem + mod - (uint32_t)base_mod) % mod;
                    uint64_t j = ((uint64_t)diff * rl->inv840_m) % mod;
                    uint64_t p_first = j * 840ULL + r840;
                    if (p_first < rl->min_p) {
                        uint64_t need = rl->min_p - p_first;
                        uint64_t step_p = (uint64_t)mod * 840ULL;
                        j += ((need + step_p - 1ULL) / step_p) * mod;
                    }
                    for (; j < k_len; j += mod) bits[j >> 6] |= (1ULL << (j & 63));
                }
                ctx->t_scalar += now_sec() - t0;
            } else {
                double t0 = now_sec();
                apply_tmpl_copy(bits, tmplA[ri], P_A, posA, n_words);
                apply_tmpl_or(bits, tmplB[ri], P_B, posB, n_words);
                apply_tmpl_or(bits, tmplC[ri], P_C, posC, n_words);
                apply_tmpl_or(bits, tmplD[ri], P_D, posD, n_words);
                posA = (posA + (uint32_t)(CHUNK_WORDS % P_A)) % P_A;
                posB = (posB + (uint32_t)(CHUNK_WORDS % P_B)) % P_B;
                posC = (posC + (uint32_t)(CHUNK_WORDS % P_C)) % P_C;
                posD = (posD + (uint32_t)(CHUNK_WORDS % P_D)) % P_D;
                double t1 = now_sec();
                ctx->t_tmpl += t1 - t0;

                for (int pi = 0; pi < n_comp_scalar; pi++) {
                    uint32_t q = comp_scalar_primes[pi];
                    uint64_t j = off_comp_sc[pi];
                    for (; j < k_len; j += q) bits[j >> 6] |= (1ULL << (j & 63));
                    off_comp_sc[pi] = j - k_len;
                }
                for (int i = 0; i < n_scalar_rules; i++) {
                    uint32_t mod = scalar_rules[i].mod;
                    uint64_t j = off_rule_sc[i];
                    for (; j < k_len; j += mod) bits[j >> 6] |= (1ULL << (j & 63));
                    off_rule_sc[i] = j - k_len;
                }
                ctx->t_scalar += now_sec() - t1;
            }

            /* Tail mask */
            if (k_len < n_words * 64ULL) {
                uint64_t rem_bits = k_len & 63ULL;
                bits[n_words - 1] |= ~((1ULL << rem_bits) - 1ULL);
            }
            if ((k0 + k_len - 1ULL) * 840ULL + r840 > ctx->n_max) {
                for (uint64_t j = k_len; j > 0; j--) {
                    if ((k0 + j - 1ULL) * 840ULL + r840 > ctx->n_max)
                        bits[(j - 1) >> 6] |= (1ULL << ((j - 1) & 63));
                    else break;
                }
            }

            double tm0 = now_sec();
            for (uint64_t wi = 0; wi < n_words; wi++) {
                uint64_t w = ~bits[wi];
                while (w) {
                    int b = __builtin_ctzll(w);
                    w &= w - 1ULL;
                    uint64_t j = (wi << 6) + (uint64_t)b;
                    uint64_t p = (k0 + j) * 840ULL + r840;
                    if (p <= 7 || p > ctx->n_max) continue;
                    ctx->raw_cands++;
                    if (!is_prime64(p)) continue;
                    ctx->surviving_primes++;

                    int found = 0;
                    Witness wit = {0};
                    int wtype = 0;
                    for (int e = 3; e <= E_MAX; e += 4) {
                        uint64_t K_e = (p + (uint64_t)e) / 4ULL;
                        if (find_pair_mod_e(K_e, e, sc, &wit)) {
                            if ((__uint128_t)4 * wit.a * wit.b * wit.d != (__uint128_t)p + (uint64_t)e ||
                                (wit.a + wit.b) % (uint64_t)e != 0) {
                                fprintf(stderr, "FATAL T2 p=%llu e=%d\n", (unsigned long long)p, e);
                                exit(2);
                            }
                            found = 1; wtype = 2; break;
                        }
                        uint64_t M_e = (uint64_t)(((__uint128_t)p * (uint64_t)e + 1ULL) / 4ULL);
                        if (find_pair_mod_e(M_e, e, sc, &wit)) {
                            if ((__uint128_t)4 * wit.a * wit.b * wit.d != (__uint128_t)p * (uint64_t)e + 1ULL ||
                                (wit.a + wit.b) % (uint64_t)e != 0) {
                                fprintf(stderr, "FATAL T1 p=%llu e=%d\n", (unsigned long long)p, e);
                                exit(2);
                            }
                            found = 1; wtype = 1; break;
                        }
                    }
                    if (!found) {
                        ctx->unresolved++;
                        fprintf(stderr, "UNRESOLVED SURVIVOR p=%llu\n", (unsigned long long)p);
                    } else {
                        SurvivorRec rec = {p, wit.e, wtype, wit};
                        insert_top(ctx->top, &ctx->n_top, &rec);
                    }
                }
            }
            ctx->t_mr_solve += now_sec() - tm0;

            local_done++;
            if (local_done == 1024 || ci + 1 == ctx->ci_end) {
                uint64_t done = __atomic_add_fetch(&g_work_done, local_done, __ATOMIC_RELAXED);
                local_done = 0;
                if (g_work_total >= 1200) {
                    uint64_t pct = (done * 100ULL) / g_work_total;
                    uint64_t nxt = __atomic_load_n(&g_next_pct, __ATOMIC_RELAXED);
                    if (pct >= nxt && __atomic_compare_exchange_n(&g_next_pct, &nxt, nxt + 20, 0,
                                                                  __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
                        struct timespec now;
                        clock_gettime(CLOCK_MONOTONIC, &now);
                        double dt = (now.tv_sec - g_t0.tv_sec) + (now.tv_nsec - g_t0.tv_nsec) * 1e-9;
                        double eff_n = (double)ctx->n_max * ((double)done / (double)g_work_total);
                        printf("  [progress %3llu%%] elapsed=%.2fs  rate=%.2e ints/s\n",
                               (unsigned long long)pct, dt, eff_n / (dt > 1e-9 ? dt : 1e-9));
                        fflush(stdout);
                    }
                }
            }
        }
    }

    es_aligned_free(bits);
    free(off_comp);
    free(off_comp_sc);
    free(off_rule_all);
    free(off_rule_sc);
    free(sc);
    return NULL;
}

int main(int argc, char **argv) {
    uint64_t n_max = 1000000000000ULL;
    const char *json_out = "stage11_sieve.json";
    if (argc >= 2) n_max = strtoull(argv[1], NULL, 10);
    if (argc >= 3) g_filter_prime_limit = (uint32_t)strtoul(argv[2], NULL, 10);
    if (argc >= 4) g_comp_u_limit = (uint32_t)strtoul(argv[3], NULL, 10);
    if (argc >= 5) g_mode = atoi(argv[4]);
    if (argc >= 6) json_out = argv[5];

    if (g_filter_prime_limit > MAX_PRIME_LIMIT) g_filter_prime_limit = MAX_PRIME_LIMIT;

    clock_gettime(CLOCK_MONOTONIC, &g_t0);
    printf("==========================================================================\n");
    printf("STAGE 11: SALEZ FULL + AVX2 L1-TEMPLATE SIEVE (16T) <= %llu\n", (unsigned long long)n_max);
    printf("  mode=%d | filter_prime_limit=%u | comp_u_limit=%u\n",
           g_mode, g_filter_prime_limit, g_comp_u_limit);
    printf("==========================================================================\n");
    fflush(stdout);

    init_primes(g_filter_prime_limit);
    build_filters();
    build_templates();
    if (!run_filter_selftest()) return 1;

    uint64_t total_k = (n_max / 840ULL) + 1ULL;
    uint64_t n_chunks = (total_k + CHUNK_K - 1ULL) / CHUNK_K;
    uint64_t mordell_cands = total_k * 6ULL;
    g_work_total = n_chunks * 6ULL;
    uint64_t per_thread = (n_chunks + NUM_THREADS - 1ULL) / NUM_THREADS;

    pthread_t threads[NUM_THREADS];
    WorkerCtx *ctxs = (WorkerCtx *)calloc(NUM_THREADS, sizeof(WorkerCtx));
    for (int i = 0; i < NUM_THREADS; i++) {
        ctxs[i].tid = i;
        ctxs[i].n_max = n_max;
        ctxs[i].total_k = total_k;
        ctxs[i].ci_start = (uint64_t)i * per_thread;
        uint64_t ce = (uint64_t)(i + 1) * per_thread;
        ctxs[i].ci_end = (ce < n_chunks) ? ce : n_chunks;
        pthread_create(&threads[i], NULL, worker, &ctxs[i]);
    }
    for (int i = 0; i < NUM_THREADS; i++) pthread_join(threads[i], NULL);

    uint64_t raw_cands = 0, surv_primes = 0, unresolved = 0;
    double sum_tmpl = 0, sum_scalar = 0, sum_mr = 0;
    SurvivorRec g_top[TOP_K];
    int ng = 0;
    for (int i = 0; i < NUM_THREADS; i++) {
        raw_cands += ctxs[i].raw_cands;
        surv_primes += ctxs[i].surviving_primes;
        unresolved += ctxs[i].unresolved;
        sum_tmpl += ctxs[i].t_tmpl;
        sum_scalar += ctxs[i].t_scalar;
        sum_mr += ctxs[i].t_mr_solve;
        for (int j = 0; j < ctxs[i].n_top; j++) insert_top(g_top, &ng, &ctxs[i].top[j]);
    }

    struct timespec t1;
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - g_t0.tv_sec) + (t1.tv_nsec - g_t0.tv_nsec) * 1e-9;
    double elim_pct = 100.0 * (1.0 - (double)raw_cands / (double)mordell_cands);
    double sum_tot = sum_tmpl + sum_scalar + sum_mr;
    if (sum_tot < 1e-9) sum_tot = 1.0;
    double proj_1e15_min = (elapsed * (1e15 / (double)n_max)) / 60.0;

    printf("  Mordell-840 candidates : %llu\n", (unsigned long long)mordell_cands);
    printf("  Raw bitset survivors   : %llu (%.6f%% eliminated BEFORE MR!)\n",
           (unsigned long long)raw_cands, elim_pct);
    printf("  Surviving primes solved: %llu\n", (unsigned long long)surv_primes);
    printf("  Unresolved             : %llu\n", (unsigned long long)unresolved);
    printf("  Wall-clock time        : %.3f s  (%.2e ints/s, proj 10^15 = %.1f min)\n",
           elapsed, (double)n_max / elapsed, proj_1e15_min);
    printf("  Thread-time breakdown  : tmpl=%.1f%% | scalar=%.1f%% | MR+solve=%.1f%%\n",
           100.0 * sum_tmpl / sum_tot, 100.0 * sum_scalar / sum_tot, 100.0 * sum_mr / sum_tot);

    FILE *fp = fopen(json_out, "w");
    if (fp) {
        fprintf(fp, "{\n");
        fprintf(fp, "  \"n_max\": %llu,\n", (unsigned long long)n_max);
        fprintf(fp, "  \"mode\": %d,\n", g_mode);
        fprintf(fp, "  \"filter_prime_limit\": %u,\n", g_filter_prime_limit);
        fprintf(fp, "  \"comp_u_limit\": %u,\n", g_comp_u_limit);
        fprintf(fp, "  \"n_rules_dedup\": %d,\n  \"n_scalar_rules\": %d,\n", n_rules, n_scalar_rules);
        fprintf(fp, "  \"raw_by_kind\": [%d, %d, %d, %d, %d, %d],\n",
                n_raw_by_kind[1], n_raw_by_kind[2], n_raw_by_kind[3],
                n_raw_by_kind[4], n_raw_by_kind[5], n_raw_by_kind[6]);
        fprintf(fp, "  \"mordell_cands\": %llu,\n", (unsigned long long)mordell_cands);
        fprintf(fp, "  \"raw_cands_surviving\": %llu,\n", (unsigned long long)raw_cands);
        fprintf(fp, "  \"elim_pct_before_mr\": %.6f,\n", elim_pct);
        fprintf(fp, "  \"surviving_primes\": %llu,\n", (unsigned long long)surv_primes);
        fprintf(fp, "  \"unresolved\": %llu,\n", (unsigned long long)unresolved);
        fprintf(fp, "  \"elapsed_s\": %.4f,\n", elapsed);
        fprintf(fp, "  \"ints_per_s\": %.2f,\n", (double)n_max / elapsed);
        fprintf(fp, "  \"proj_1e15_min\": %.2f,\n", proj_1e15_min);
        fprintf(fp, "  \"pct_tmpl\": %.2f,\n  \"pct_scalar\": %.2f,\n  \"pct_mr_solve\": %.2f,\n",
                100.0 * sum_tmpl / sum_tot, 100.0 * sum_scalar / sum_tot, 100.0 * sum_mr / sum_tot);
        fprintf(fp, "  \"top_survivors\": [\n");
        for (int i = 0; i < ng; i++) {
            fprintf(fp,
                "    {\"p\": %llu, \"min_e\": %d, \"type\": \"%s\", \"a\": %llu, \"b\": %llu, \"c\": %llu, \"d\": %llu}%s\n",
                (unsigned long long)g_top[i].p, g_top[i].min_e,
                g_top[i].type == 1 ? "I" : "II",
                (unsigned long long)g_top[i].w.a, (unsigned long long)g_top[i].w.b,
                (unsigned long long)g_top[i].w.c, (unsigned long long)g_top[i].w.d,
                (i + 1 < ng) ? "," : "");
        }
        fprintf(fp, "  ]\n}\n");
        fclose(fp);
    }

    free(all_rules);
    free(scalar_rules);
    free(ctxs);
    return (unresolved == 0) ? 0 : 1;
}
