/* Stage 26: 16-Core C Kneser Stabilizer |K(M_q)| Census Engine (5,500,000 Pairs)
 *
 * Extends Stage 22 (stage22_additive_crossover.c) with discrete-log cyclic u128
 * bitmasks on (Z/qZ)* (q <= 71, L = q - 1 <= 70 < 128) to measure exact:
 *   - Divisor-residue set Sigma_q(M_q) = { d mod q : d | M_q }
 *   - Difference set D_q(M_q) = Sigma_q(M_q) * Sigma_q(M_q)^{-1}
 *   - Multiplicative Kneser stabilizers |K_Sigma(M_q)| and |K_D(M_q)|
 *   - Off-stabilizer prime multiplicity Omega_{G \ K_Sigma}(M_q)
 *   - Trivial-QR (r ≡ 1 mod q) enrichment vs non-trivial Kneser containers (|K_Sigma| > 1)
 *
 * Audits Lean 4 Family 13 invariants across all 5,500,000 (p, q) pairs:
 *   1. Exact parity with Stage 22 on pure_QR, add_avoid, solved at every (scale, q)
 *   2. Unsolved => |K_Sigma| and |K_D| are odd divisors of (q - 1)/2 (Theorem #62)
 *   3. Safe primes q ∈ {11, 23, 47, 59} in add_avoid => |K_Sigma| = |K_D| = 1 (100%)
 *   4. Sharpened coset bound: 1 + Omega_{G \ K_Sigma} <= |Sigma_q|/|K_Sigma| <= (q-1)/(2*|K_Sigma|)
 *   5. Lean Theorem #58: q = 23 and 12 | M_23 => zero additive avoidance
 *
 * CLI:
 *   stage26_kneser_stabilizer.exe <json_out>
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

#define NUM_THREADS 16
#define N_QS 10
#define MAX_SMALL_P 10000
#define MAX_K_VAL 72

static const uint32_t QS[N_QS] = {7, 11, 19, 23, 31, 43, 47, 59, 67, 71};
static const int IS_SAFE_Q[N_QS] = {0, 1, 0, 1, 0, 0, 1, 1, 0, 0}; /* (q-1)/2 prime for q>7 */
static const int THM46_T[N_QS] = {1, 0, 0, 5, 0, 0, 11, 0, 0, 17};
static const int THM46_ACTIVE[N_QS] = {1, 0, 0, 1, 0, 0, 1, 0, 0, 1};

static uint32_t g_primes[1500];
static int g_nprimes = 0;
static uint8_t g_is_comp[MAX_SMALL_P + 1];
static int8_t  g_leg[N_QS][72];
static uint8_t g_dlog[N_QS][72];
static uint8_t g_divs[N_QS][32];
static int     g_ndivs[N_QS];
static uint32_t g_prim_root[N_QS];

static inline double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static inline int popcount128(u128 x) {
    return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
}

static inline int ctz128(u128 x) {
    uint64_t lo = (uint64_t)x;
    if (lo) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((uint64_t)(x >> 64));
}

static inline u128 rotL_u128(u128 m, int s, int L, u128 full) {
    if (s == 0) return m;
    return ((m << s) | (m >> (L - s))) & full;
}

static inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * b) % m);
}

static uint64_t powmod64(uint64_t b, uint64_t e, uint64_t m) {
    uint64_t r = 1; b %= m;
    while (e) { if (e & 1) r = mulmod64(r, b, m); b = mulmod64(b, b, m); e >>= 1; }
    return r;
}

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t bs[12] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == bs[i]) return 1;
        if (n % bs[i] == 0) return 0;
    }
    uint64_t d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t a = bs[i]; if (a >= n) break;
        uint64_t x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int c = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod64(x, x, n);
            if (x == n - 1) { c = 0; break; }
        }
        if (c) return 0;
    }
    return 1;
}

static inline u128 addmod128(u128 a, u128 b, u128 m) {
    a %= m; b %= m;
    return (a >= m - b) ? (a - (m - b)) : (a + b);
}

static inline u128 mulmod128(u128 a, u128 b, u128 m) {
    a %= m; b %= m;
    if (m <= (u128)UINT64_MAX) return (u128)(((u128)(uint64_t)a * (uint64_t)b) % m);
    if (m < ((u128)1 << 68)) {
        const u128 mask58 = (((u128)1) << 58) - 1;
        u128 t1 = (((a >> 58) * b) % m);
        t1 = (t1 << 58) % m;
        u128 t2 = ((a & mask58) * b) % m;
        return addmod128(t1, t2, m);
    }
    u128 res = 0;
    while (b > 0) {
        if (b & 1) res = addmod128(res, a, m);
        a = addmod128(a, a, m);
        b >>= 1;
    }
    return res;
}

static u128 powmod128(u128 b, u128 e, u128 m) {
    u128 r = 1; b %= m;
    while (e > 0) { if (e & 1) r = mulmod128(r, b, m); b = mulmod128(b, b, m); e >>= 1; }
    return r;
}

static u128 gcd128(u128 a, u128 b) {
    while (b > 0) { u128 t = a % b; a = b; b = t; }
    return a;
}

static int is_prime128(u128 n) {
    if (n <= (u128)UINT64_MAX) return is_prime64((uint64_t)n);
    static const uint64_t bs[12] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if ((n % bs[i]) == 0) return 0;
    }
    u128 d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        u128 a = bs[i];
        u128 x = powmod128(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int c = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod128(x, x, n);
            if (x == n - 1) { c = 0; break; }
        }
        if (c) return 0;
    }
    return 1;
}

static uint64_t pollard_brent64(uint64_t n, uint64_t c_seed) {
    if ((n & 1) == 0) return 2;
    uint64_t c = c_seed % (n - 1); if (c == 0) c = 1;
    uint64_t y = 2 % n, r = 1, q = 1, g = 1, x = 0, ys = 0;
    while (g == 1) {
        x = y;
        for (uint64_t i = 0; i < r; i++) y = (uint64_t)(((u128)y * y + c) % n);
        uint64_t k = 0;
        while (k < r && g == 1) {
            ys = y;
            uint64_t lim = (r - k < 128) ? (r - k) : 128;
            for (uint64_t i = 0; i < lim; i++) {
                y = (uint64_t)(((u128)y * y + c) % n);
                uint64_t diff = (x > y) ? (x - y) : (y - x);
                q = mulmod64(q, diff, n);
            }
            g = gcd64(q, n); k += lim;
        }
        r <<= 1;
    }
    if (g == n) {
        do {
            ys = (uint64_t)(((u128)ys * ys + c) % n);
            uint64_t diff = (x > ys) ? (x - ys) : (ys - x);
            g = gcd64(diff, n);
        } while (g == 1);
    }
    return g;
}

static u128 pollard_brent128(u128 n, uint64_t c_seed) {
    if (n <= (u128)UINT64_MAX) return (u128)pollard_brent64((uint64_t)n, c_seed);
    if ((n & 1) == 0) return 2;
    u128 c = (u128)c_seed % (n - 1); if (c == 0) c = 1;
    u128 y = 2 % n, r = 1, q = 1, g = 1, x = 0, ys = 0;
    while (g == 1) {
        x = y;
        for (u128 i = 0; i < r; i++) y = addmod128(mulmod128(y, y, n), c, n);
        u128 k = 0;
        while (k < r && g == 1) {
            ys = y;
            u128 lim = (r - k < 128) ? (r - k) : 128;
            for (u128 i = 0; i < lim; i++) {
                y = addmod128(mulmod128(y, y, n), c, n);
                u128 diff = (x > y) ? (x - y) : (y - x);
                q = mulmod128(q, diff, n);
            }
            g = gcd128(q, n); k += lim;
        }
        r <<= 1;
    }
    if (g == n) {
        do {
            ys = addmod128(mulmod128(ys, ys, n), c, n);
            u128 diff = (x > ys) ? (x - ys) : (ys - x);
            g = gcd128(diff, n);
        } while (g == 1);
    }
    return g;
}

typedef struct { u128 p; int e; } Fac;

static void factor_rec64(uint64_t n, u128 *raw, int *cnt) {
    if (n <= 1) return;
    if (is_prime64(n)) { raw[(*cnt)++] = (u128)n; return; }
    uint64_t d = n;
    for (uint64_t c = 1; d == n; c++) d = pollard_brent64(n, c);
    factor_rec64(d, raw, cnt);
    factor_rec64(n / d, raw, cnt);
}

static void factor_rec128(u128 n, u128 *raw, int *cnt) {
    if (n <= 1) return;
    if (n <= (u128)UINT64_MAX) { factor_rec64((uint64_t)n, raw, cnt); return; }
    if (is_prime128(n)) { raw[(*cnt)++] = n; return; }
    u128 d = n;
    for (uint64_t c = 1; d == n; c++) d = pollard_brent128(n, c);
    factor_rec128(d, raw, cnt);
    factor_rec128(n / d, raw, cnt);
}

static int cmp_u128(const void *a, const void *b) {
    u128 x = *(const u128 *)a, y = *(const u128 *)b;
    return (x > y) - (x < y);
}

static int factor_Mq(u128 n, Fac *facs) {
    u128 raw[128];
    int rcnt = 0;
    while ((n & 1) == 0) { raw[rcnt++] = 2; n >>= 1; }
    for (int i = 1; i < g_nprimes && g_primes[i] <= 1000; i++) {
        uint64_t sp = g_primes[i];
        if (n <= (u128)UINT64_MAX && sp * sp > (uint64_t)n) break;
        while ((n % sp) == 0) { raw[rcnt++] = (u128)sp; n /= sp; }
    }
    if (n > 1) {
        if (n < 1000000ULL) raw[rcnt++] = n;
        else factor_rec128(n, raw, &rcnt);
    }
    if (rcnt == 0) return 0;
    qsort(raw, (size_t)rcnt, sizeof(u128), cmp_u128);
    int nf = 0;
    for (int i = 0; i < rcnt; i++) {
        if (nf > 0 && facs[nf - 1].p == raw[i]) facs[nf - 1].e++;
        else facs[nf++] = (Fac){raw[i], 1};
    }
    return nf;
}

static void init_tables(void) {
    memset(g_is_comp, 0, sizeof(g_is_comp));
    g_is_comp[0] = g_is_comp[1] = 1;
    for (uint32_t i = 2; i <= MAX_SMALL_P; i++) {
        if (!g_is_comp[i]) {
            g_primes[g_nprimes++] = i;
            if (i * i <= MAX_SMALL_P) {
                for (uint32_t j = i * i; j <= MAX_SMALL_P; j += i) g_is_comp[j] = 1;
            }
        }
    }
    for (int qi = 0; qi < N_QS; qi++) {
        uint32_t q = QS[qi];
        uint32_t L = q - 1;
        /* Collect divisors of L sorted descending */
        int nd = 0;
        for (uint32_t d = L; d >= 1; d--) {
            if (L % d == 0) g_divs[qi][nd++] = (uint8_t)d;
        }
        g_ndivs[qi] = nd;

        /* Find smallest primitive root g0 mod q */
        uint32_t g0 = 2;
        for (; g0 < q; g0++) {
            int ok = 1;
            for (int di = 0; di < nd; di++) {
                uint32_t d = g_divs[qi][di];
                if (d == L) continue;
                if (powmod64(g0, d, q) == 1) { ok = 0; break; }
            }
            if (ok) break;
        }
        g_prim_root[qi] = g0;
        g_dlog[qi][0] = 255;
        g_leg[qi][0] = 0;
        uint32_t cur = 1;
        for (uint32_t k = 0; k < L; k++) {
            g_dlog[qi][cur] = (uint8_t)k;
            g_leg[qi][cur] = (k & 1) ? -1 : 1;
            cur = (cur * g0) % q;
        }
    }
}

static inline int stab_order(u128 mask, int qi) {
    int L = (int)QS[qi] - 1;
    u128 full = (((u128)1) << L) - 1;
    if (mask == full) return L;
    int nd = g_ndivs[qi];
    for (int di = 1; di < nd; di++) {
        int d = (int)g_divs[qi][di];
        if (d == 1) return 1;
        int stride = L / d;
        if (rotL_u128(mask, stride, L, full) == mask) return d;
    }
    return 1;
}

typedef struct {
    uint64_t tot[N_QS];
    uint64_t qr_fail[N_QS];
    uint64_t add_fail[N_QS];
    uint64_t solved[N_QS];

    uint64_t k_sigma_add[N_QS][MAX_K_VAL];
    uint64_t k_diff_add[N_QS][MAX_K_VAL];
    uint64_t k_sigma_pqr[N_QS][MAX_K_VAL];
    uint64_t k_sigma_sol[N_QS][MAX_K_VAL];

    uint64_t add_has_r1[N_QS];
    uint64_t add_triv_k_has_r1[N_QS];
    uint64_t add_triv_k_no_r1[N_QS];
    uint64_t add_nontriv_k_has_r1[N_QS];
    uint64_t add_nontriv_k_no_r1[N_QS];
    uint64_t add_om_ge4_tot[N_QS];
    uint64_t add_om_ge4_has_r1[N_QS];
    uint64_t add_om_ge4_nontriv_k[N_QS];

    uint64_t add_sigma_sum[N_QS];
    uint64_t add_diff_sum[N_QS];
    uint64_t add_coset_sum[N_QS];
    uint64_t add_omega_off_sum[N_QS];

    uint64_t thm46_hits[N_QS];
    uint64_t thm46_viol[N_QS];
    uint64_t q23_12dvd_hits;
    uint64_t q23_12dvd_viol;

    uint64_t q_div_viol;
    uint64_t odd_qnr_viol;
    uint64_t pure_qr_sol_viol;
    uint64_t unsolved_even_stab_viol;
    uint64_t safe_prime_add_gt1_viol;
    uint64_t coset_bound_viol;
    uint64_t q7_add_viol;
} ScaleStats;

typedef struct {
    const uint64_t *primes;
    size_t n_primes;
    size_t next_idx;
    ScaleStats st[NUM_THREADS];
} WorkCtx;

WorkCtx g_ctx;

static void *worker_fn(void *arg) {
    size_t tid = (size_t)arg;
    WorkCtx *ctx = &g_ctx;
    ScaleStats *st = &ctx->st[tid];
    memset(st, 0, sizeof(*st));
    Fac facs[64];

    for (;;) {
        size_t i0 = __atomic_fetch_add(&ctx->next_idx, 256, __ATOMIC_RELAXED);
        if (i0 >= ctx->n_primes) break;
        size_t i1 = i0 + 256;
        if (i1 > ctx->n_primes) i1 = ctx->n_primes;

        for (size_t i = i0; i < i1; i++) {
            uint64_t p = ctx->primes[i];
            for (int qi = 0; qi < N_QS; qi++) {
                uint32_t q = QS[qi];
                int L = (int)q - 1;
                int halfL = L >> 1;
                u128 full = (((u128)1) << L) - 1;
                u128 target_bit = ((u128)1) << halfL;

                u128 Mq = ((u128)p * (u128)q + 1) >> 2;
                int nf = factor_Mq(Mq, facs);

                int has_q = 0;
                int omega_tot = 0;
                int omega_qnr = 0;
                int has_r1 = 0;
                int v2 = 0, v3 = 0;

                u128 sigma = (u128)1;
                for (int fi = 0; fi < nf; fi++) {
                    u128 pr = facs[fi].p;
                    int ex = facs[fi].e;
                    if (pr == (u128)q) { has_q = 1; break; }
                    if (pr == 2) v2 = ex;
                    else if (pr == 3) v3 = ex;
                    uint32_t rmod = (uint32_t)(pr % (u128)q);
                    if (rmod == 1) has_r1 = 1;
                    omega_tot += ex;
                    if (g_leg[qi][rmod] == -1) omega_qnr += ex;

                    int step = (int)g_dlog[qi][rmod];
                    if (step != 0 && sigma != full) {
                        u128 nxt = sigma;
                        int acc = 0;
                        for (int k = 1; k <= ex; k++) {
                            acc += step;
                            if (acc >= L) acc -= L;
                            nxt |= rotL_u128(sigma, acc, L, full);
                            if (nxt == full) break;
                        }
                        sigma = nxt;
                    }
                }
                if (has_q) { st->q_div_viol++; continue; }
                if (omega_qnr & 1) st->odd_qnr_viol++;

                u128 diff = 0;
                if (sigma == full) {
                    diff = full;
                } else {
                    u128 cur = sigma;
                    while (cur) {
                        int s = ctz128(cur);
                        cur &= (cur - 1);
                        int shift = (s == 0) ? 0 : (L - s);
                        diff |= rotL_u128(sigma, shift, L, full);
                        if (diff == full) break;
                    }
                }

                int is_pure_qr = (omega_qnr == 0);
                int sol = (diff & target_bit) != 0;
                if (is_pure_qr && sol) st->pure_qr_sol_viol++;

                int ks = stab_order(sigma, qi);
                int kd = stab_order(diff, qi);
                int sig_sz = popcount128(sigma);
                int dif_sz = popcount128(diff);

                st->tot[qi]++;
                if (is_pure_qr) {
                    st->qr_fail[qi]++;
                    st->k_sigma_pqr[qi][ks]++;
                } else if (!sol) {
                    st->add_fail[qi]++;
                    st->k_sigma_add[qi][ks]++;
                    st->k_diff_add[qi][kd]++;
                    if (q == 7) st->q7_add_viol++;

                    if (has_r1) st->add_has_r1[qi]++;
                    if (ks == 1) {
                        if (has_r1) st->add_triv_k_has_r1[qi]++;
                        else st->add_triv_k_no_r1[qi]++;
                    } else {
                        if (has_r1) st->add_nontriv_k_has_r1[qi]++;
                        else st->add_nontriv_k_no_r1[qi]++;
                    }
                    if (omega_tot >= 4) {
                        st->add_om_ge4_tot[qi]++;
                        if (has_r1) st->add_om_ge4_has_r1[qi]++;
                        if (ks > 1) st->add_om_ge4_nontriv_k[qi]++;
                    }

                    /* Off-stabilizer prime multiplicity */
                    int stride = L / ks;
                    int omega_off = 0;
                    for (int fi = 0; fi < nf; fi++) {
                        uint32_t rmod = (uint32_t)(facs[fi].p % (u128)q);
                        if (((int)g_dlog[qi][rmod] % stride) != 0) {
                            omega_off += facs[fi].e;
                        }
                    }
                    st->add_sigma_sum[qi] += (uint64_t)sig_sz;
                    st->add_diff_sum[qi] += (uint64_t)dif_sz;
                    st->add_coset_sum[qi] += (uint64_t)(sig_sz / ks);
                    st->add_omega_off_sum[qi] += (uint64_t)omega_off;

                    /* Lean 4 Family 13 invariants */
                    if (((ks & 1) == 0) || ((kd & 1) == 0)) st->unsolved_even_stab_viol++;
                    if (IS_SAFE_Q[qi] && (ks != 1 || kd != 1)) st->safe_prime_add_gt1_viol++;
                    int cosets = sig_sz / ks;
                    if ((1 + omega_off > cosets) || (cosets > (halfL / ks))) {
                        st->coset_bound_viol++;
                    }
                } else {
                    st->solved[qi]++;
                    st->k_sigma_sol[qi][ks]++;
                }

                if (!sol && (((ks & 1) == 0) || ((kd & 1) == 0))) {
                    st->unsolved_even_stab_viol++;
                }

                if (!is_pure_qr && THM46_ACTIVE[qi] && v2 >= THM46_T[qi]) {
                    st->thm46_hits[qi]++;
                    if (!sol) st->thm46_viol[qi]++;
                }
                if (!is_pure_qr && q == 23 && v2 >= 2 && v3 >= 1) {
                    st->q23_12dvd_hits++;
                    if (!sol) st->q23_12dvd_viol++;
                }
            }
        }
    }
    return NULL;
}

static uint64_t *sample_primes_1mod24(uint64_t start, size_t count) {
    uint64_t *arr = (uint64_t *)malloc(count * sizeof(uint64_t));
    if (!arr) { fprintf(stderr, "OOM primes\n"); exit(1); }
    uint64_t rem = start % 24ULL;
    uint64_t p = start + ((25ULL - rem) % 24ULL);
    if (p <= start) p += 24ULL;
    size_t got = 0;
    while (got < count) {
        if (is_prime64(p)) arr[got++] = p;
        p += 24ULL;
    }
    return arr;
}

static ScaleStats run_scale(uint64_t start, size_t count, double *out_dt) {
    double t0 = now_sec();
    uint64_t *ps = sample_primes_1mod24(start, count);
    g_ctx.primes = ps;
    g_ctx.n_primes = count;
    g_ctx.next_idx = 0;

    pthread_t ths[NUM_THREADS];
    for (int t = 0; t < NUM_THREADS; t++) {
        pthread_create(&ths[t], NULL, worker_fn, (void *)(size_t)t);
    }
    for (int t = 0; t < NUM_THREADS; t++) pthread_join(ths[t], NULL);

    ScaleStats agg;
    memset(&agg, 0, sizeof(agg));
    for (int t = 0; t < NUM_THREADS; t++) {
        const ScaleStats *s = &g_ctx.st[t];
        for (int qi = 0; qi < N_QS; qi++) {
            agg.tot[qi] += s->tot[qi];
            agg.qr_fail[qi] += s->qr_fail[qi];
            agg.add_fail[qi] += s->add_fail[qi];
            agg.solved[qi] += s->solved[qi];
            for (int k = 0; k < MAX_K_VAL; k++) {
                agg.k_sigma_add[qi][k] += s->k_sigma_add[qi][k];
                agg.k_diff_add[qi][k] += s->k_diff_add[qi][k];
                agg.k_sigma_pqr[qi][k] += s->k_sigma_pqr[qi][k];
                agg.k_sigma_sol[qi][k] += s->k_sigma_sol[qi][k];
            }
            agg.add_has_r1[qi] += s->add_has_r1[qi];
            agg.add_triv_k_has_r1[qi] += s->add_triv_k_has_r1[qi];
            agg.add_triv_k_no_r1[qi] += s->add_triv_k_no_r1[qi];
            agg.add_nontriv_k_has_r1[qi] += s->add_nontriv_k_has_r1[qi];
            agg.add_nontriv_k_no_r1[qi] += s->add_nontriv_k_no_r1[qi];
            agg.add_om_ge4_tot[qi] += s->add_om_ge4_tot[qi];
            agg.add_om_ge4_has_r1[qi] += s->add_om_ge4_has_r1[qi];
            agg.add_om_ge4_nontriv_k[qi] += s->add_om_ge4_nontriv_k[qi];
            agg.add_sigma_sum[qi] += s->add_sigma_sum[qi];
            agg.add_diff_sum[qi] += s->add_diff_sum[qi];
            agg.add_coset_sum[qi] += s->add_coset_sum[qi];
            agg.add_omega_off_sum[qi] += s->add_omega_off_sum[qi];
            agg.thm46_hits[qi] += s->thm46_hits[qi];
            agg.thm46_viol[qi] += s->thm46_viol[qi];
        }
        agg.q23_12dvd_hits += s->q23_12dvd_hits;
        agg.q23_12dvd_viol += s->q23_12dvd_viol;
        agg.q_div_viol += s->q_div_viol;
        agg.odd_qnr_viol += s->odd_qnr_viol;
        agg.pure_qr_sol_viol += s->pure_qr_sol_viol;
        agg.unsolved_even_stab_viol += s->unsolved_even_stab_viol;
        agg.safe_prime_add_gt1_viol += s->safe_prime_add_gt1_viol;
        agg.coset_bound_viol += s->coset_bound_viol;
        agg.q7_add_viol += s->q7_add_viol;
    }
    free(ps);
    *out_dt = now_sec() - t0;
    return agg;
}

static void write_hist_json(FILE *jf, const uint64_t hist[MAX_K_VAL]) {
    fprintf(jf, "{");
    int first = 1;
    for (int k = 1; k < MAX_K_VAL; k++) {
        if (hist[k] == 0) continue;
        fprintf(jf, "%s\"%d\": %llu", first ? "" : ", ", k, (unsigned long long)hist[k]);
        first = 0;
    }
    fprintf(jf, "}");
}

static void write_scale_json(FILE *jf, const char *label, uint64_t start, size_t n_p,
                             const ScaleStats *s, double dt, int trailing_comma) {
    fprintf(jf, "    \"%s\": {\n", label);
    fprintf(jf, "      \"start\": %llu, \"n_primes\": %zu, \"pairs\": %zu, \"elapsed_s\": %.3f,\n",
            (unsigned long long)start, n_p, n_p * (size_t)N_QS, dt);
    fprintf(jf, "      \"moduli\": {\n");
    for (int qi = 0; qi < N_QS; qi++) {
        uint64_t na = s->add_fail[qi];
        double mean_sig = na ? (double)s->add_sigma_sum[qi] / (double)na : 0.0;
        double mean_dif = na ? (double)s->add_diff_sum[qi] / (double)na : 0.0;
        double mean_cos = na ? (double)s->add_coset_sum[qi] / (double)na : 0.0;
        double mean_off = na ? (double)s->add_omega_off_sum[qi] / (double)na : 0.0;
        fprintf(jf, "        \"%u\": {\n", QS[qi]);
        fprintf(jf, "          \"is_safe_prime\": %s, \"prim_root\": %u,\n",
                IS_SAFE_Q[qi] ? "true" : "false", g_prim_root[qi]);
        fprintf(jf, "          \"tot\": %llu, \"pure_QR\": %llu, \"add_avoid\": %llu, \"solved\": %llu,\n",
                (unsigned long long)s->tot[qi],
                (unsigned long long)s->qr_fail[qi],
                (unsigned long long)s->add_fail[qi],
                (unsigned long long)s->solved[qi]);
        fprintf(jf, "          \"thm46_hits\": %llu, \"thm46_viol\": %llu,\n",
                (unsigned long long)s->thm46_hits[qi],
                (unsigned long long)s->thm46_viol[qi]);
        fprintf(jf, "          \"add_avoid_stats\": {\"has_r1\": %llu, \"triv_k_has_r1\": %llu, \"triv_k_no_r1\": %llu, "
                "\"nontriv_k_has_r1\": %llu, \"nontriv_k_no_r1\": %llu, \"om_ge4_tot\": %llu, "
                "\"om_ge4_has_r1\": %llu, \"om_ge4_nontriv_k\": %llu, "
                "\"mean_sigma\": %.4f, \"mean_diff\": %.4f, \"mean_cosets\": %.4f, \"mean_omega_off\": %.4f},\n",
                (unsigned long long)s->add_has_r1[qi],
                (unsigned long long)s->add_triv_k_has_r1[qi],
                (unsigned long long)s->add_triv_k_no_r1[qi],
                (unsigned long long)s->add_nontriv_k_has_r1[qi],
                (unsigned long long)s->add_nontriv_k_no_r1[qi],
                (unsigned long long)s->add_om_ge4_tot[qi],
                (unsigned long long)s->add_om_ge4_has_r1[qi],
                (unsigned long long)s->add_om_ge4_nontriv_k[qi],
                mean_sig, mean_dif, mean_cos, mean_off);
        fprintf(jf, "          \"k_sigma_add_avoid\": ");
        write_hist_json(jf, s->k_sigma_add[qi]);
        fprintf(jf, ",\n          \"k_diff_add_avoid\": ");
        write_hist_json(jf, s->k_diff_add[qi]);
        fprintf(jf, ",\n          \"k_sigma_pure_QR\": ");
        write_hist_json(jf, s->k_sigma_pqr[qi]);
        fprintf(jf, ",\n          \"k_sigma_solved\": ");
        write_hist_json(jf, s->k_sigma_sol[qi]);
        fprintf(jf, "\n        }%s\n", (qi + 1 < N_QS) ? "," : "");
    }
    fprintf(jf, "      }\n");
    fprintf(jf, "    }%s\n", trailing_comma ? "," : "");
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <json_out>\n", argv[0]);
        return 1;
    }
    const char *json_out = argv[1];
    init_tables();

    double t_all = now_sec();
    const char *labels[4] = {"1e8", "1e11", "1e14", "1e18"};
    const uint64_t starts[4] = {
        100000000ULL,
        100000000000ULL,
        100000000000000ULL,
        1000000000000000000ULL
    };
    const size_t counts[4] = {200000, 200000, 100000, 50000};

    ScaleStats ss[4];
    double dts[4];
    uint64_t g_pairs = 0, g_qdiv = 0, g_odd = 0, g_pqrs = 0, g_q7 = 0;
    uint64_t g_even_stab = 0, g_safe_gt1 = 0, g_coset = 0, g_t46v = 0;
    uint64_t g_q23_12_hits = 0, g_q23_12_viol = 0;

    for (int si = 0; si < 4; si++) {
        ss[si] = run_scale(starts[si], counts[si], &dts[si]);
        g_pairs += (uint64_t)counts[si] * (uint64_t)N_QS;
        g_qdiv += ss[si].q_div_viol;
        g_odd += ss[si].odd_qnr_viol;
        g_pqrs += ss[si].pure_qr_sol_viol;
        g_q7 += ss[si].q7_add_viol;
        g_even_stab += ss[si].unsolved_even_stab_viol;
        g_safe_gt1 += ss[si].safe_prime_add_gt1_viol;
        g_coset += ss[si].coset_bound_viol;
        g_q23_12_hits += ss[si].q23_12dvd_hits;
        g_q23_12_viol += ss[si].q23_12dvd_viol;
        for (int qi = 0; qi < N_QS; qi++) g_t46v += ss[si].thm46_viol[qi];
        printf("[%4s] %6zu primes (%7zu pairs) in %6.2fs | safe_gt1=%llu coset_v=%llu\n",
               labels[si], counts[si], counts[si] * N_QS, dts[si],
               (unsigned long long)ss[si].safe_prime_add_gt1_viol,
               (unsigned long long)ss[si].coset_bound_viol);
        fflush(stdout);
    }

    double tot_elapsed = now_sec() - t_all;
    printf("\n=== GLOBAL KNESER INVARIANTS (%llu pairs, %.2fs) ===\n",
           (unsigned long long)g_pairs, tot_elapsed);
    printf("  q_div=%llu odd_qnr=%llu pure_qr_sol=%llu q7_add=%llu\n",
           (unsigned long long)g_qdiv, (unsigned long long)g_odd,
           (unsigned long long)g_pqrs, (unsigned long long)g_q7);
    printf("  even_stab=%llu safe_gt1=%llu coset_bound=%llu thm46_viol=%llu\n",
           (unsigned long long)g_even_stab, (unsigned long long)g_safe_gt1,
           (unsigned long long)g_coset, (unsigned long long)g_t46v);
    printf("  q23_12dvd (Thm #58): hits=%llu viol=%llu\n",
           (unsigned long long)g_q23_12_hits, (unsigned long long)g_q23_12_viol);

    FILE *jf = fopen(json_out, "w");
    if (!jf) { fprintf(stderr, "Cannot write %s\n", json_out); return 2; }
    fprintf(jf, "{\n");
    fprintf(jf, "  \"stage\": 26,\n");
    fprintf(jf, "  \"total_pairs\": %llu,\n", (unsigned long long)g_pairs);
    fprintf(jf, "  \"elapsed_s\": %.3f,\n", tot_elapsed);
    fprintf(jf, "  \"invariants\": {\n");
    fprintf(jf, "    \"q_div_violations\": %llu,\n", (unsigned long long)g_qdiv);
    fprintf(jf, "    \"odd_qnr_violations\": %llu,\n", (unsigned long long)g_odd);
    fprintf(jf, "    \"pure_qr_solved_violations\": %llu,\n", (unsigned long long)g_pqrs);
    fprintf(jf, "    \"q7_add_avoid_violations\": %llu,\n", (unsigned long long)g_q7);
    fprintf(jf, "    \"unsolved_even_stab_violations\": %llu,\n", (unsigned long long)g_even_stab);
    fprintf(jf, "    \"safe_prime_add_avoid_gt1_violations\": %llu,\n", (unsigned long long)g_safe_gt1);
    fprintf(jf, "    \"coset_bound_violations\": %llu,\n", (unsigned long long)g_coset);
    fprintf(jf, "    \"theorem46_violations\": %llu,\n", (unsigned long long)g_t46v);
    fprintf(jf, "    \"q23_12dvd_hits\": %llu,\n", (unsigned long long)g_q23_12_hits);
    fprintf(jf, "    \"q23_12dvd_violations\": %llu\n", (unsigned long long)g_q23_12_viol);
    fprintf(jf, "  },\n");
    fprintf(jf, "  \"scales\": {\n");
    for (int si = 0; si < 4; si++) {
        write_scale_json(jf, labels[si], starts[si], counts[si], &ss[si], dts[si], si + 1 < 4);
    }
    fprintf(jf, "  }\n}\n");
    fclose(jf);

    int bad = (g_qdiv || g_odd || g_pqrs || g_q7 || g_even_stab ||
               g_safe_gt1 || g_coset || g_t46v || g_q23_12_viol);
    return bad ? 1 : 0;
}
