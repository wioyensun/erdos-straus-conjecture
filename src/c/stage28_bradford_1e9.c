/* Stage 28: 16-Core Exact Bradford (2024) f(p) = f_1(p) + f_2(p) Engine up to 10^9
 *
 * Extends Mihnea & Dumitru (arXiv:2509.00128, N=66,737 Mordell-840 primes <= 3.5e7,
 * S_1/S_2 = 12,763,383 / 5,838,200 = 2.1862) to 10^9 via an exact algebraic split:
 *   - Type II (f_2): exact O(p^{1/2} log^2 p) split at K0_2 = isqrt(p).
 *       II-A: k <= K0_2 (k ≡ 3 mod 4), segmented sieve on x = (p + k)/4, d | x^2, d <= x, d ≡ -x (mod k).
 *       II-B: k >  K0_2, direct enumeration of (t, w, m) with 4*t*u*w = p + k, k*m = u + w, w <= u, gcd(u,w)=1.
 *   - Type I  (f_1): exact O(p^{2/3}) sieve-powered 3-way partition on (K0, W0).
 *       I-A : k <= K0 (k ≡ 3 mod 4), segmented sieve on x = (p + k)/4, d | x^2, d ≡ -p*x (mod k).
 *       I-C1: k >  K0, t*w^2 <= W0, sieve p^2 + 4*t*w^2, divisors k | (p^2+4tw^2) with 4tw | (p+k), gcd(u,w)=1.
 *       I-C2: k >  K0, t*w^2 >  W0, m = (4*t*u^2+1)/k <= M0 = floor(((p+1)^2+1)/((K0+1)*(W0+1))),
 *             linear AP sieve on M_m = (m*p + 1)/4, two-pointer residue matching u + b ≡ 0 (mod m).
 *
 * Note on Type II uniqueness: d <= x <=> u >= w (since d = t*w^2, x = t*u*w).
 * Note on Type I uniqueness: every (t, u, w) with gcd(u,w)=1, x = t*u*w in [(p+3)/4, (p+1)/2]
 *   corresponds bijectively to one divisor d = t*w^2 | x^2 with d ≡ -p*x (mod k=4x-p).
 *
 * CLI modes:
 *   stage28_bradford_1e9.exe --parity-csv <stage12_fp_census.csv>
 *   stage28_bradford_1e9.exe --bench-35m <n_primes>
 *   stage28_bradford_1e9.exe --bench-1e9 <n_primes>
 *   stage28_bradford_1e9.exe --full-ladder <json_out>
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
#define PRIME_LIMIT   100000U
#define MAX_FAC       24
#define MAX_DIVS      16384
#define SEG_SIZE      65536U

static const uint32_t MORDELL_840[6] = {1, 121, 169, 289, 361, 529};

static uint32_t *g_primes = NULL;
static int       g_nprimes = 0;

static volatile uint64_t g_div_overflows = 0;

static inline double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static inline uint64_t isqrt64(uint64_t n) {
    uint64_t r = (uint64_t)sqrt((double)n);
    while ((u128)(r + 1) * (r + 1) <= n) r++;
    while ((u128)r * r > n) r--;
    return r;
}

static inline uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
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

static uint64_t modinv64(uint64_t a, uint64_t m) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)m, newr = (int64_t)(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp;
        tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (r != 1) return 0;
    if (t < 0) t += (int64_t)m;
    return (uint64_t)t;
}

static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    static const uint32_t sp[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) {
        if (n == sp[i]) return 1;
        if (n % sp[i] == 0) return 0;
    }
    static const uint64_t bs[7] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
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

/* Overflow-safe 64-bit Brent Pollard's rho */
static uint64_t pollard_brent64(uint64_t n, uint64_t *rng) {
    if ((n & 1) == 0) return 2;
    if (n % 3 == 0) return 3;
    for (int attempt = 0; attempt < 64; attempt++) {
        *rng = (*rng) * 6364136223846793005ULL + 1442695040888963407ULL;
        uint64_t c = (*rng % (n - 1)) + 1;
        *rng = (*rng) * 6364136223846793005ULL + 1442695040888963407ULL;
        uint64_t y = (*rng % (n - 1)) + 1;
        uint64_t r = 1, q = 1, g = 1, x = y, ys = y;
        const uint64_t M = 64;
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

static void init_primes(void) {
    uint8_t *comp = (uint8_t *)calloc(PRIME_LIMIT + 1, 1);
    if (!comp) { fprintf(stderr, "OOM primes\n"); exit(1); }
    for (uint32_t i = 2; i * i <= PRIME_LIMIT; i++) {
        if (!comp[i]) {
            for (uint32_t j = i * i; j <= PRIME_LIMIT; j += i) comp[j] = 1;
        }
    }
    int cnt = 0;
    for (uint32_t i = 2; i <= PRIME_LIMIT; i++) if (!comp[i]) cnt++;
    g_primes = (uint32_t *)malloc((size_t)cnt * sizeof(uint32_t));
    if (!g_primes) { fprintf(stderr, "OOM g_primes\n"); exit(1); }
    int k = 0;
    for (uint32_t i = 2; i <= PRIME_LIMIT; i++) if (!comp[i]) g_primes[k++] = i;
    g_nprimes = k;
    free(comp);
}

typedef struct {
    uint64_t p[MAX_FAC];
    uint8_t  e[MAX_FAC];
    int      nf;
} FacList;

static inline void add_fac(FacList *fl, uint64_t q, uint8_t ex) {
    for (int i = 0; i < fl->nf; i++) {
        if (fl->p[i] == q) { fl->e[i] = (uint8_t)(fl->e[i] + ex); return; }
    }
    if (fl->nf < MAX_FAC) {
        fl->p[fl->nf] = q;
        fl->e[fl->nf] = ex;
        fl->nf++;
    }
}

static void factor_rec64(uint64_t n, FacList *fl, uint64_t *rng) {
    if (n <= 1) return;
    if (is_prime64(n)) { add_fac(fl, n, 1); return; }
    uint64_t d = pollard_brent64(n, rng);
    if (d == n) { add_fac(fl, n, 1); return; }
    factor_rec64(d, fl, rng);
    factor_rec64(n / d, fl, rng);
}

/* Complete divisor enumeration into caller buffer; flags overflow if exceeded */
static int gen_divs(const FacList *fl, uint64_t *divs, int cap) {
    int nd = 1;
    divs[0] = 1;
    for (int i = 0; i < fl->nf; i++) {
        int cur = nd;
        uint64_t pp = 1;
        uint64_t q = fl->p[i];
        uint8_t e = fl->e[i];
        for (uint8_t s = 1; s <= e; s++) {
            pp *= q;
            for (int j = 0; j < cur; j++) {
                if (nd >= cap) {
                    __atomic_fetch_add(&g_div_overflows, 1, __ATOMIC_RELAXED);
                    return nd;
                }
                divs[nd++] = divs[j] * pp;
            }
        }
    }
    return nd;
}

/* Recursive DFS divisor visitor for Part I-C1 (ZERO buffer limit!) */
typedef struct {
    uint64_t p;
    uint64_t K0;
    uint64_t k_max;
    uint64_t tw4;
    uint64_t w;
    uint64_t hits;
} C1Ctx;

static void dfs_c1(const FacList *fl, int idx, uint64_t cur, C1Ctx *ctx) {
    if (cur > ctx->k_max) return;
    if (idx == fl->nf) {
        if (cur > ctx->K0) {
            uint64_t sum = ctx->p + cur;
            if (sum % ctx->tw4 == 0) {
                uint64_t u = sum / ctx->tw4;
                if (gcd64(u, ctx->w) == 1) ctx->hits++;
            }
        }
        return;
    }
    uint64_t q = fl->p[idx];
    uint8_t  e = fl->e[idx];
    uint64_t v = cur;
    for (uint8_t s = 0; s <= e; s++) {
        if (v > ctx->k_max) break;
        dfs_c1(fl, idx + 1, v, ctx);
        if (s < e) {
            if (v > ctx->k_max / q) break;
            v *= q;
        }
    }
}

/* Recursive DFS divisor visitor for Part I-A & II-A (ZERO buffer limit!) */
typedef struct {
    uint64_t x;
    uint64_t k;
    uint64_t t1;
    uint64_t t2;
    int      do_f1;
    int      do_f2;
    uint64_t f1;
    uint64_t f2;
} ADfsCtx;

static void dfs_A(const FacList *fl, int idx, uint64_t cur, ADfsCtx *ctx) {
    if (idx == fl->nf) {
        uint64_t dm = cur % ctx->k;
        if (ctx->do_f1 && dm == ctx->t1) ctx->f1++;
        if (ctx->do_f2 && cur <= ctx->x && dm == ctx->t2) ctx->f2++;
        return;
    }
    uint64_t q = fl->p[idx];
    uint8_t  e2 = (uint8_t)(fl->e[idx] * 2);
    uint64_t v = cur;
    for (uint8_t s = 0; s <= e2; s++) {
        dfs_A(fl, idx + 1, v, ctx);
        if (s < e2) v *= q;
    }
}

/* Pair for sorting divisors by (d % m) in Part I-C2 */
typedef struct {
    uint64_t r;
    uint64_t d;
} RemDiv;

static int cmp_remdiv(const void *a, const void *b) {
    const RemDiv *x = (const RemDiv *)a;
    const RemDiv *y = (const RemDiv *)b;
    if (x->r < y->r) return -1;
    if (x->r > y->r) return 1;
    return 0;
}

typedef struct {
    uint64_t *cof;
    FacList  *fac;
    uint64_t *divs;
    RemDiv   *rdivs;
} Scratch;

static void scratch_init(Scratch *sc) {
    sc->cof   = (uint64_t *)malloc((size_t)SEG_SIZE * sizeof(uint64_t));
    sc->fac   = (FacList  *)malloc((size_t)SEG_SIZE * sizeof(FacList));
    sc->divs  = (uint64_t *)malloc((size_t)MAX_DIVS * sizeof(uint64_t));
    sc->rdivs = (RemDiv   *)malloc((size_t)MAX_DIVS * sizeof(RemDiv));
    if (!sc->cof || !sc->fac || !sc->divs || !sc->rdivs) {
        fprintf(stderr, "OOM scratch\n"); exit(1);
    }
}

static void scratch_free(Scratch *sc) {
    free(sc->cof);
    free(sc->fac);
    free(sc->divs);
    free(sc->rdivs);
}

/* Exact segmented-sieve evaluation of Part I-A (k <= K0_1) and II-A (k <= K0_2) simultaneously.
 * Note: x = (p + k)/4 runs over contiguous integers [x_lo, x_hi_A].
 */
static void eval_part_A(uint64_t p, uint64_t K0_1, uint64_t K0_2, uint64_t k_max,
                        Scratch *sc, uint64_t *out_f1, uint64_t *out_f2) {
    uint64_t Kmax_A = (K0_1 > K0_2) ? K0_1 : K0_2;
    if (Kmax_A > k_max) Kmax_A = k_max;
    uint64_t x_lo = (p + 3ULL) / 4ULL;
    uint64_t x_hi = (p + Kmax_A) / 4ULL;
    uint64_t sq_hi = isqrt64(x_hi);
    uint64_t f1 = 0, f2 = 0;

    for (uint64_t base = x_lo; base <= x_hi; base += SEG_SIZE) {
        uint64_t len = x_hi - base + 1ULL;
        if (len > SEG_SIZE) len = SEG_SIZE;
        for (uint64_t i = 0; i < len; i++) {
            sc->cof[i] = base + i;
            sc->fac[i].nf = 0;
        }
        for (int pi = 0; pi < g_nprimes; pi++) {
            uint32_t q = g_primes[pi];
            if (q > sq_hi) break;
            uint64_t rem = base % q;
            uint64_t i0 = (rem == 0) ? 0 : (q - rem);
            for (uint64_t i = i0; i < len; i += q) {
                uint64_t v = sc->cof[i];
                uint8_t ex = 0;
                while (v % q == 0) { v /= q; ex++; }
                sc->cof[i] = v;
                FacList *fl = &sc->fac[i];
                fl->p[fl->nf] = q;
                fl->e[fl->nf] = ex;
                fl->nf++;
            }
        }
        for (uint64_t i = 0; i < len; i++) {
            uint64_t x = base + i;
            uint64_t k = 4ULL * x - p;
            int do1 = (k <= K0_1 && k <= k_max);
            int do2 = (k <= K0_2 && k <= k_max);
            if (!do1 && !do2) continue;
            FacList *fl = &sc->fac[i];
            if (sc->cof[i] > 1) {
                fl->p[fl->nf] = sc->cof[i];
                fl->e[fl->nf] = 1;
                fl->nf++;
            }
            uint64_t xm = x % k;
            uint64_t t2 = (xm == 0) ? 0 : (k - xm);
            uint64_t pm = p % k;
            uint64_t t1 = mulmod64((pm == 0) ? 0 : (k - pm), xm, k);
            ADfsCtx ctx = { x, k, t1, t2, do1, do2, 0, 0 };
            dfs_A(fl, 0, 1, &ctx);
            f1 += ctx.f1;
            f2 += ctx.f2;
        }
    }
    *out_f1 = f1;
    *out_f2 = f2;
}

/* Exact O(p^{1/2} log^2 p) Part II-B (k > K0_2) */
static uint64_t eval_part_II_B(uint64_t p, uint64_t K0_2, uint64_t k_max) {
    if (K0_2 >= k_max) return 0;
    uint64_t twm_max = (p / (K0_2 + 1ULL) + 1ULL) / 2ULL + 1ULL;
    uint64_t hits = 0;
    for (uint64_t t = 1; t <= twm_max; t++) {
        uint64_t w_max = twm_max / t;
        for (uint64_t w = 1; w <= w_max; w++) {
            uint64_t tw = t * w;
            uint64_t m_max = twm_max / tw;
            uint64_t num = p + 4ULL * tw * w;
            uint64_t tw4 = 4ULL * tw;
            for (uint64_t m = 1; m <= m_max; m++) {
                uint64_t den = tw4 * m - 1ULL;
                if (num % den == 0) {
                    uint64_t k = num / den;
                    if (k > K0_2 && k <= k_max) {
                        uint64_t u = m * k - w;
                        if (u >= w && gcd64(u, w) == 1) hits++;
                    }
                }
            }
        }
    }
    return hits;
}

/* Exact Part I-C1 (k > K0_1 and t*w^2 <= W0) with linear sieve on p^2 + 4*t*w^2 */
static uint64_t eval_part_I_C1(uint64_t p, uint64_t K0_1, uint64_t W0, uint64_t k_max,
                               Scratch *sc, uint64_t *rng) {
    if (K0_1 >= k_max || W0 == 0) return 0;
    uint64_t p2 = p * p;
    uint64_t w_lim = isqrt64(W0);
    uint64_t hits = 0;
    const uint32_t sieve_qmax = 2000U;

    for (uint64_t w = 1; w <= w_lim; w++) {
        uint64_t w2 = w * w;
        uint64_t t_lim = W0 / w2;
        uint64_t step = 4ULL * w2;
        uint64_t tw4_base = 4ULL * w;

        for (uint64_t t_base = 1; t_base <= t_lim; t_base += SEG_SIZE) {
            uint64_t len = t_lim - t_base + 1ULL;
            if (len > SEG_SIZE) len = SEG_SIZE;
            for (uint64_t i = 0; i < len; i++) {
                sc->cof[i] = p2 + (t_base + i) * step;
                sc->fac[i].nf = 0;
            }
            /* Odd primes q <= sieve_qmax (note p^2 + 4*t*w^2 is always odd) */
            if (t_lim >= 32) {
                for (int pi = 1; pi < g_nprimes; pi++) {
                    uint32_t q = g_primes[pi];
                    if (q > sieve_qmax) break;
                    if (w % q == 0) continue;
                    /* Need p^2 + t * step ≡ 0 (mod q) => t ≡ -p^2 * step^{-1} (mod q) */
                    uint64_t a = step % q;
                    uint64_t inv = modinv64(a, q);
                    uint64_t pm = p % q;
                    uint64_t rhs = (pm == 0) ? 0 : (q - mulmod64(pm, pm, q));
                    uint64_t t0 = mulmod64(rhs, inv, q);
                    uint64_t bmod = t_base % q;
                    uint64_t i0 = (t0 + q - bmod) % q;
                    for (uint64_t i = i0; i < len; i += q) {
                        uint64_t v = sc->cof[i];
                        uint8_t ex = 0;
                        while (v % q == 0) { v /= q; ex++; }
                        sc->cof[i] = v;
                        FacList *fl = &sc->fac[i];
                        if (fl->nf < MAX_FAC) {
                            fl->p[fl->nf] = q;
                            fl->e[fl->nf] = ex;
                            fl->nf++;
                        }
                    }
                }
            } else {
                for (uint64_t i = 0; i < len; i++) {
                    uint64_t v = sc->cof[i];
                    FacList *fl = &sc->fac[i];
                    for (int pi = 1; pi < g_nprimes && g_primes[pi] <= 500U; pi++) {
                        uint32_t q = g_primes[pi];
                        if (v % q == 0) {
                            uint8_t ex = 0;
                            while (v % q == 0) { v /= q; ex++; }
                            if (fl->nf < MAX_FAC) {
                                fl->p[fl->nf] = q;
                                fl->e[fl->nf] = ex;
                                fl->nf++;
                            }
                        }
                    }
                    sc->cof[i] = v;
                }
            }
            for (uint64_t i = 0; i < len; i++) {
                uint64_t t = t_base + i;
                FacList *fl = &sc->fac[i];
                uint64_t rem = sc->cof[i];
                if (rem > 1) factor_rec64(rem, fl, rng);
                C1Ctx ctx = { p, K0_1, k_max, tw4_base * t, w, 0 };
                dfs_c1(fl, 0, 1, &ctx);
                hits += ctx.hits;
            }
        }
    }
    return hits;
}

/* Exact Part I-C2 (k > K0_1 and t*w^2 > W0) with linear AP sieve on M_m = (m*p + 1)/4 */
static uint64_t eval_part_I_C2(uint64_t p, uint64_t K0_1, uint64_t W0, uint64_t k_max,
                               Scratch *sc, uint64_t *rng) {
    if (K0_1 >= k_max) return 0;
    u128 num = (u128)(p + 1ULL) * (u128)(p + 1ULL) + 1;
    u128 den = (u128)(K0_1 + 1ULL) * (u128)(W0 + 1ULL);
    uint64_t M0 = (uint64_t)(num / den) + 1ULL;
    if (M0 < 3) return 0;
    uint64_t n_m = (M0 - 3ULL) / 4ULL + 1ULL;
    uint64_t hits = 0;
    const uint32_t sieve_qmax = 8000U;
    uint64_t Mm_start = (3ULL * p + 1ULL) / 4ULL;

    for (uint64_t j_base = 0; j_base < n_m; j_base += SEG_SIZE) {
        uint64_t len = n_m - j_base;
        if (len > SEG_SIZE) len = SEG_SIZE;
        for (uint64_t i = 0; i < len; i++) {
            sc->cof[i] = Mm_start + (j_base + i) * p;
            sc->fac[i].nf = 0;
        }
        /* Linear AP sieve: Mm(j_base + i) = base_val + i * p */
        for (int pi = 0; pi < g_nprimes; pi++) {
            uint32_t q = g_primes[pi];
            if (q > sieve_qmax) break;
            uint64_t pm = p % q;
            if (pm == 0) continue;
            uint64_t base_val = Mm_start + j_base * p;
            uint64_t rem = base_val % q;
            uint64_t i0 = (rem == 0) ? 0 : mulmod64(q - rem, modinv64(pm, q), q);
            for (uint64_t i = i0; i < len; i += q) {
                uint64_t v = sc->cof[i];
                uint8_t ex = 0;
                while (v % q == 0) { v /= q; ex++; }
                sc->cof[i] = v;
                FacList *fl = &sc->fac[i];
                if (fl->nf < MAX_FAC) {
                    fl->p[fl->nf] = q;
                    fl->e[fl->nf] = ex;
                    fl->nf++;
                }
            }
        }

        for (uint64_t i = 0; i < len; i++) {
            uint64_t j = j_base + i;
            uint64_t m = 3ULL + 4ULL * j;
            uint64_t Mm = Mm_start + j * p;
            FacList *fl = &sc->fac[i];
            uint64_t rem = sc->cof[i];
            if (rem > 1) factor_rec64(rem, fl, rng);

            int nd = gen_divs(fl, sc->divs, MAX_DIVS);
            for (int a = 0; a < nd; a++) {
                sc->rdivs[a].r = sc->divs[a] % m;
                sc->rdivs[a].d = sc->divs[a];
            }
            qsort(sc->rdivs, (size_t)nd, sizeof(RemDiv), cmp_remdiv);

            /* Count pairs (u, b) with u*b | Mm and u + b ≡ 0 (mod m) via two pointers */
            /* Residue 0 with residue 0 */
            int z_end = 0;
            while (z_end < nd && sc->rdivs[z_end].r == 0) z_end++;
            for (int a = 0; a < z_end; a++) {
                uint64_t u = sc->rdivs[a].d;
                uint64_t qv = Mm / u;
                for (int b_i = 0; b_i < z_end; b_i++) {
                    uint64_t b = sc->rdivs[b_i].d;
                    if (b > qv || (qv % b) != 0) continue;
                    uint64_t w = (u + b) / m;
                    if (gcd64(u, w) != 1) continue;
                    uint64_t t = qv / b;
                    if ((u128)t * w * w > W0) {
                        uint64_t x = t * u * w;
                        uint64_t k = 4ULL * x - p;
                        if (k > K0_1 && k <= k_max) hits++;
                    }
                }
            }
            /* Complementary nonzero residues r_L + r_R == m */
            int L = z_end;
            int R = nd - 1;
            while (L <= R) {
                uint64_t sum = sc->rdivs[L].r + sc->rdivs[R].r;
                if (sum < m) {
                    L++;
                } else if (sum > m) {
                    R--;
                } else {
                    uint64_t rL = sc->rdivs[L].r;
                    uint64_t rR = sc->rdivs[R].r;
                    int L_end = L;
                    while (L_end < nd && sc->rdivs[L_end].r == rL) L_end++;
                    int R_beg = R;
                    while (R_beg >= L && sc->rdivs[R_beg].r == rR) R_beg--;
                    R_beg++;

                    for (int a = L; a < L_end; a++) {
                        uint64_t u = sc->rdivs[a].d;
                        uint64_t qv = Mm / u;
                        for (int b_i = R_beg; b_i <= R; b_i++) {
                            uint64_t b = sc->rdivs[b_i].d;
                            if (b <= qv && (qv % b) == 0) {
                                uint64_t w = (u + b) / m;
                                if (gcd64(u, w) == 1) {
                                    uint64_t t = qv / b;
                                    if ((u128)t * w * w > W0) {
                                        uint64_t x = t * u * w;
                                        uint64_t k = 4ULL * x - p;
                                        if (k > K0_1 && k <= k_max) hits++;
                                    }
                                }
                            }
                            if (rL != rR) {
                                /* Symmetric pair (u = b_val, b = u_val) */
                                uint64_t u2 = b, b2 = u;
                                uint64_t qv2 = Mm / u2;
                                if (b2 <= qv2 && (qv2 % b2) == 0) {
                                    uint64_t w2 = (u2 + b2) / m;
                                    if (gcd64(u2, w2) == 1) {
                                        uint64_t t2 = qv2 / b2;
                                        if ((u128)t2 * w2 * w2 > W0) {
                                            uint64_t x2 = t2 * u2 * w2;
                                            uint64_t k2 = 4ULL * x2 - p;
                                            if (k2 > K0_1 && k2 <= k_max) hits++;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    L = L_end;
                    R = R_beg - 1;
                }
            }
        }
    }
    return hits;
}

static void eval_bradford_exact(uint64_t p, int force_split,
                                Scratch *sc, uint64_t *rng,
                                uint64_t *out_f1, uint64_t *out_f2) {
    uint64_t x_hi = (p + 1ULL) / 2ULL;
    uint64_t k_max = 4ULL * x_hi - p;
    uint64_t K0_2 = isqrt64(p);
    if (K0_2 > k_max) K0_2 = k_max;

    double cbrt_p = cbrt((double)p);
    double cbrt2 = cbrt_p * cbrt_p;
    uint64_t K0_1, W0;
    if (!force_split && p < 300000ULL) {
        K0_1 = k_max;
        W0 = 0;
    } else if (p < 5000000ULL) {
        K0_1 = (uint64_t)(4.0 * cbrt2);
        W0   = (uint64_t)(0.12 * cbrt2);
    } else {
        /* Optimal 3-way balance measured at 10^9: K0 ≈ 24*p^{2/3}, W0 ≈ 0.045*p^{2/3} */
        K0_1 = (uint64_t)(24.0 * cbrt2);
        W0   = (uint64_t)(0.045 * cbrt2);
    }
    if (K0_1 < 3) K0_1 = 3;
    if (K0_1 > k_max) K0_1 = k_max;
    if (W0 < 1 && K0_1 < k_max) W0 = 1;

    uint64_t f1_A = 0, f2_A = 0;
    eval_part_A(p, K0_1, K0_2, k_max, sc, &f1_A, &f2_A);
    uint64_t f2_B = eval_part_II_B(p, K0_2, k_max);
    uint64_t f1_C1 = eval_part_I_C1(p, K0_1, W0, k_max, sc, rng);
    uint64_t f1_C2 = eval_part_I_C2(p, K0_1, W0, k_max, sc, rng);

    *out_f1 = f1_A + f1_C1 + f1_C2;
    *out_f2 = f2_A + f2_B;
}

typedef struct {
    const uint64_t *primes;
    uint64_t *f1;
    uint64_t *f2;
    size_t n;
    int force_split;
    size_t next_idx;
} WorkBatch;

static void *batch_worker(void *arg) {
    WorkBatch *wb = (WorkBatch *)arg;
    Scratch sc;
    scratch_init(&sc);
    uint64_t rng = 0x9E3779B97F4A7C15ULL ^ (uintptr_t)&sc;
    for (;;) {
        size_t i = __atomic_fetch_add(&wb->next_idx, 1, __ATOMIC_RELAXED);
        if (i >= wb->n) break;
        eval_bradford_exact(wb->primes[i], wb->force_split, &sc, &rng, &wb->f1[i], &wb->f2[i]);
    }
    scratch_free(&sc);
    return NULL;
}

static void run_batch(const uint64_t *primes, size_t n, int force_split,
                      uint64_t *f1, uint64_t *f2, double *elapsed_s) {
    double t0 = now_sec();
    WorkBatch wb = { primes, f1, f2, n, force_split, 0 };
    int nt = (n < (size_t)NUM_THREADS) ? (int)n : NUM_THREADS;
    if (nt < 1) nt = 1;
    pthread_t th[NUM_THREADS];
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, batch_worker, &wb);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    *elapsed_s = now_sec() - t0;
}

static uint64_t *collect_mordell840_range(uint64_t lo, uint64_t hi, size_t *out_n) {
    size_t cap = 4096, n = 0;
    uint64_t *arr = (uint64_t *)malloc(cap * sizeof(uint64_t));
    for (uint64_t k = lo / 840ULL; ; k++) {
        int done = 1;
        for (int ri = 0; ri < 6; ri++) {
            uint64_t p = k * 840ULL + MORDELL_840[ri];
            if (p <= hi) done = 0;
            if (p >= lo && p <= hi && p > 7 && is_prime64(p)) {
                if (n == cap) { cap *= 2; arr = (uint64_t *)realloc(arr, cap * sizeof(uint64_t)); }
                arr[n++] = p;
            }
        }
        if (done) break;
    }
    *out_n = n;
    return arr;
}

static uint64_t *collect_mordell840_count(uint64_t lo, size_t target, size_t *out_n) {
    uint64_t *arr = (uint64_t *)malloc(target * sizeof(uint64_t));
    size_t n = 0;
    for (uint64_t k = lo / 840ULL; n < target; k++) {
        for (int ri = 0; ri < 6 && n < target; ri++) {
            uint64_t p = k * 840ULL + MORDELL_840[ri];
            if (p >= lo && p > 7 && is_prime64(p)) {
                arr[n++] = p;
            }
        }
    }
    *out_n = n;
    return arr;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static int run_parity_csv(const char *csv_path) {
    FILE *fi = fopen(csv_path, "r");
    if (!fi) { fprintf(stderr, "Cannot open %s\n", csv_path); return 1; }
    char line[256];
    if (!fgets(line, sizeof(line), fi)) { fclose(fi); return 1; }
    size_t cap = 4096, n = 0;
    uint64_t *ps = (uint64_t *)malloc(cap * sizeof(uint64_t));
    uint64_t *ef1 = (uint64_t *)malloc(cap * sizeof(uint64_t));
    uint64_t *ef2 = (uint64_t *)malloc(cap * sizeof(uint64_t));
    while (fgets(line, sizeof(line), fi)) {
        uint64_t p, f1, f2;
        if (sscanf(line, "%llu,%llu,%llu",
                   (unsigned long long *)&p, (unsigned long long *)&f1, (unsigned long long *)&f2) == 3) {
            if (n == cap) {
                cap *= 2;
                ps = (uint64_t *)realloc(ps, cap * sizeof(uint64_t));
                ef1 = (uint64_t *)realloc(ef1, cap * sizeof(uint64_t));
                ef2 = (uint64_t *)realloc(ef2, cap * sizeof(uint64_t));
            }
            ps[n] = p; ef1[n] = f1; ef2[n] = f2; n++;
        }
    }
    fclose(fi);

    uint64_t *f1 = (uint64_t *)calloc(n, sizeof(uint64_t));
    uint64_t *f2 = (uint64_t *)calloc(n, sizeof(uint64_t));
    double dt = 0.0;
    /* Force the full 3-way O(p^{2/3}) split on EVERY prime to stress-test I-A, I-C1, I-C2, II-A, II-B! */
    run_batch(ps, n, 1, f1, f2, &dt);
    size_t mis = 0;
    for (size_t i = 0; i < n; i++) {
        if (f1[i] != ef1[i] || f2[i] != ef2[i]) {
            if (mis < 10) {
                fprintf(stderr, "MISMATCH p=%llu: got (%llu,%llu) expected (%llu,%llu)\n",
                        (unsigned long long)ps[i], (unsigned long long)f1[i], (unsigned long long)f2[i],
                        (unsigned long long)ef1[i], (unsigned long long)ef2[i]);
            }
            mis++;
        }
    }
    printf("Parity CSV %s: %zu/%zu EXACT MATCH (mismatches=%zu, div_overflows=%llu, elapsed=%.3fs)\n",
           csv_path, n - mis, n, mis, (unsigned long long)g_div_overflows, dt);
    free(ps); free(ef1); free(ef2); free(f1); free(f2);
    return (mis == 0 && g_div_overflows == 0) ? 0 : 2;
}

typedef struct {
    const char *label;
    uint64_t lo;
    uint64_t hi;
    size_t   count; /* 0 = exhaustive [lo, hi] */
} LadderSpec;

static void write_slice_json(FILE *fp, const char *label, int exhaustive,
                             const uint64_t *ps, const uint64_t *f1, const uint64_t *f2,
                             size_t n, double elapsed_s) {
    uint64_t s1 = 0, s2 = 0, min_f = UINT64_MAX, max_f = 0, min_p = 0, max_p = 0;
    double sum_lnp = 0.0;
    uint64_t *ft = (uint64_t *)malloc(n * sizeof(uint64_t));
    for (size_t i = 0; i < n; i++) {
        s1 += f1[i];
        s2 += f2[i];
        uint64_t tot = f1[i] + f2[i];
        ft[i] = tot;
        sum_lnp += log((double)ps[i]);
        if (tot < min_f) { min_f = tot; min_p = ps[i]; }
        if (tot > max_f) { max_f = tot; max_p = ps[i]; }
    }
    qsort(ft, n, sizeof(uint64_t), cmp_u64);
    uint64_t p01 = ft[(size_t)(0.01 * (double)(n - 1))];
    uint64_t p05 = ft[(size_t)(0.05 * (double)(n - 1))];
    uint64_t med = ft[n / 2];
    free(ft);

    double mean_f1 = (double)s1 / (double)n;
    double mean_f2 = (double)s2 / (double)n;
    double mean_f  = (double)(s1 + s2) / (double)n;
    double ratio   = (s2 > 0) ? ((double)s1 / (double)s2) : 0.0;

    fprintf(fp, "    {\n");
    fprintf(fp, "      \"label\": \"%s\",\n", label);
    fprintf(fp, "      \"exhaustive\": %s,\n", exhaustive ? "true" : "false");
    fprintf(fp, "      \"n_primes\": %zu,\n", n);
    fprintf(fp, "      \"min_p\": %llu, \"max_p\": %llu,\n", (unsigned long long)ps[0], (unsigned long long)ps[n - 1]);
    fprintf(fp, "      \"mean_log_p\": %.6f,\n", sum_lnp / (double)n);
    fprintf(fp, "      \"S1\": %llu, \"S2\": %llu, \"S_total\": %llu,\n",
            (unsigned long long)s1, (unsigned long long)s2, (unsigned long long)(s1 + s2));
    fprintf(fp, "      \"S1_over_S2\": %.6f,\n", ratio);
    fprintf(fp, "      \"mean_f1\": %.4f, \"mean_f2\": %.4f, \"mean_f\": %.4f,\n", mean_f1, mean_f2, mean_f);
    fprintf(fp, "      \"median_f\": %llu, \"p05_f\": %llu, \"p01_f\": %llu,\n",
            (unsigned long long)med, (unsigned long long)p05, (unsigned long long)p01);
    fprintf(fp, "      \"min_f\": %llu, \"min_f_p\": %llu, \"max_f\": %llu, \"max_f_p\": %llu,\n",
            (unsigned long long)min_f, (unsigned long long)min_p, (unsigned long long)max_f, (unsigned long long)max_p);
    fprintf(fp, "      \"elapsed_s\": %.4f\n", elapsed_s);
    fprintf(fp, "    }");
}

static int run_primes_file(const char *in_path, const char *out_path) {
    FILE *fi = fopen(in_path, "r");
    if (!fi) { fprintf(stderr, "Cannot open %s\n", in_path); return 1; }
    size_t cap = 256, n = 0;
    uint64_t *ps = (uint64_t *)malloc(cap * sizeof(uint64_t));
    char line[128];
    while (fgets(line, sizeof(line), fi)) {
        uint64_t p = 0;
        if (sscanf(line, "%llu", (unsigned long long *)&p) == 1 && p >= 5) {
            if (n == cap) { cap *= 2; ps = (uint64_t *)realloc(ps, cap * sizeof(uint64_t)); }
            ps[n++] = p;
        }
    }
    fclose(fi);
    uint64_t *f1 = (uint64_t *)calloc(n, sizeof(uint64_t));
    uint64_t *f2 = (uint64_t *)calloc(n, sizeof(uint64_t));
    double dt = 0.0;
    run_batch(ps, n, 0, f1, f2, &dt);

    FILE *fo = fopen(out_path, "w");
    if (!fo) { fprintf(stderr, "Cannot open %s\n", out_path); return 1; }
    fprintf(fo, "{\n  \"n_primes\": %zu,\n  \"div_buffer_overflows\": %llu,\n  \"elapsed_s\": %.4f,\n  \"results\": [\n",
            n, (unsigned long long)g_div_overflows, dt);
    for (size_t i = 0; i < n; i++) {
        fprintf(fo, "    {\"p\": %llu, \"f1\": %llu, \"f2\": %llu, \"f_total\": %llu}%s\n",
                (unsigned long long)ps[i], (unsigned long long)f1[i], (unsigned long long)f2[i],
                (unsigned long long)(f1[i] + f2[i]), (i + 1 < n ? "," : ""));
    }
    fprintf(fo, "  ]\n}\n");
    fclose(fo);
    printf("Primes file %s: %zu primes in %.2fs (div_ovf=%llu)\n",
           in_path, n, dt, (unsigned long long)g_div_overflows);
    free(ps); free(f1); free(f2);
    return g_div_overflows ? 2 : 0;
}

static int run_full_ladder(const char *out_path) {
    /* Exhaustive through 2e6 + contiguous Mordell-840 slices across 10^6 -> 10^9 */
    static const LadderSpec SPECS[9] = {
        {"1e3_1e4",      1000ULL,       10000ULL,      0},
        {"1e4_1e5",      10000ULL,      100000ULL,     0},
        {"1e5_1e6",      100000ULL,     1000000ULL,    0},
        {"1e6_2e6",      1000000ULL,    2000000ULL,    0},
        {"1e7_slice",    10000000ULL,   0,             600},
        {"35m_slice",    35000000ULL,   0,             400},
        {"1e8_slice",    100000000ULL,  0,             300},
        {"3e8_slice",    300000000ULL,  0,             150},
        {"1e9_slice",    1000000000ULL, 0,             96},
    };
    const int NS = 9;
    double t_all = now_sec();
    FILE *fo = fopen(out_path, "w");
    if (!fo) { fprintf(stderr, "Cannot open %s\n", out_path); return 1; }
    fprintf(fo, "{\n  \"stage\": \"stage28_bradford_1e9\",\n  \"threads\": %d,\n  \"slices\": [\n", NUM_THREADS);

    uint64_t ex_s1 = 0, ex_s2 = 0;
    size_t ex_n = 0;

    for (int s = 0; s < NS; s++) {
        size_t n = 0;
        uint64_t *ps = (SPECS[s].count == 0)
            ? collect_mordell840_range(SPECS[s].lo, SPECS[s].hi, &n)
            : collect_mordell840_count(SPECS[s].lo, SPECS[s].count, &n);
        uint64_t *f1 = (uint64_t *)calloc(n, sizeof(uint64_t));
        uint64_t *f2 = (uint64_t *)calloc(n, sizeof(uint64_t));
        double dt = 0.0;
        run_batch(ps, n, 0, f1, f2, &dt);

        uint64_t s1 = 0, s2 = 0;
        for (size_t i = 0; i < n; i++) { s1 += f1[i]; s2 += f2[i]; }
        if (SPECS[s].count == 0) { ex_s1 += s1; ex_s2 += s2; ex_n += n; }

        printf("[%d/%d] %-10s n=%5zu  t=%6.2fs  S1=%10llu  S2=%9llu  S1/S2=%.5f  mean_f=%.2f\n",
               s + 1, NS, SPECS[s].label, n, dt,
               (unsigned long long)s1, (unsigned long long)s2,
               s2 ? (double)s1 / (double)s2 : 0.0,
               (double)(s1 + s2) / (double)n);
        fflush(stdout);

        write_slice_json(fo, SPECS[s].label, SPECS[s].count == 0, ps, f1, f2, n, dt);
        fprintf(fo, "%s\n", (s < NS - 1 ? "," : ""));
        free(ps); free(f1); free(f2);
    }

    fprintf(fo, "  ],\n");
    fprintf(fo, "  \"exhaustive_1e3_to_2e6\": {\n");
    fprintf(fo, "    \"n_primes\": %zu,\n", ex_n);
    fprintf(fo, "    \"S1\": %llu, \"S2\": %llu, \"S_total\": %llu, \"S1_over_S2\": %.6f\n",
            (unsigned long long)ex_s1, (unsigned long long)ex_s2, (unsigned long long)(ex_s1 + ex_s2),
            ex_s2 ? (double)ex_s1 / (double)ex_s2 : 0.0);
    fprintf(fo, "  },\n");
    fprintf(fo, "  \"div_buffer_overflows\": %llu,\n", (unsigned long long)g_div_overflows);
    fprintf(fo, "  \"total_elapsed_s\": %.4f\n}\n", now_sec() - t_all);
    fclose(fo);
    printf("Done in %.2f s. div_overflows=%llu\n", now_sec() - t_all, (unsigned long long)g_div_overflows);
    return g_div_overflows ? 2 : 0;
}

int main(int argc, char **argv) {
    init_primes();

    if (argc == 3 && strcmp(argv[1], "--parity-csv") == 0) {
        return run_parity_csv(argv[2]);
    }
    if (argc == 4 && strcmp(argv[1], "--primes-file") == 0) {
        return run_primes_file(argv[2], argv[3]);
    }
    if (argc == 3 && (strcmp(argv[1], "--bench-35m") == 0 || strcmp(argv[1], "--bench-1e9") == 0)) {
        uint64_t lo = (strcmp(argv[1], "--bench-35m") == 0) ? 35000000ULL : 1000000000ULL;
        size_t cnt = (size_t)strtoull(argv[2], NULL, 10);
        size_t n = 0;
        uint64_t *ps = collect_mordell840_count(lo, cnt, &n);
        uint64_t *f1 = (uint64_t *)calloc(n, sizeof(uint64_t));
        uint64_t *f2 = (uint64_t *)calloc(n, sizeof(uint64_t));
        double dt = 0.0;
        run_batch(ps, n, 0, f1, f2, &dt);
        uint64_t s1 = 0, s2 = 0;
        for (size_t i = 0; i < n; i++) { s1 += f1[i]; s2 += f2[i]; }
        printf("Bench lo=%llu n=%zu: t=%.3fs (%.4fs/prime) S1=%llu S2=%llu S1/S2=%.5f mean_f=%.2f div_ovf=%llu\n",
               (unsigned long long)lo, n, dt, dt / (double)n,
               (unsigned long long)s1, (unsigned long long)s2,
               s2 ? (double)s1 / (double)s2 : 0.0,
               (double)(s1 + s2) / (double)n, (unsigned long long)g_div_overflows);
        free(ps); free(f1); free(f2);
        return g_div_overflows ? 2 : 0;
    }
    if (argc == 3 && strcmp(argv[1], "--full-ladder") == 0) {
        return run_full_ladder(argv[2]);
    }
    fprintf(stderr, "Usage:\n"
            "  %s --parity-csv <stage12_fp_census.csv>\n"
            "  %s --bench-35m <n_primes>\n"
            "  %s --bench-1e9 <n_primes>\n"
            "  %s --full-ladder <json_out>\n", argv[0], argv[0], argv[0], argv[0]);
    return 1;
}
