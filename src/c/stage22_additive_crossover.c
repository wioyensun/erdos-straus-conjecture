/* Stage 22 (Direction C): 16-Core C Dual-Track Additive-Avoidance Crossover Engine
 *
 * Ports Stage 19's exact two-track analysis (pure-QR vs non-QR additive avoidance)
 * to 16-core native C with u128 bitmask DP over (Z/qZ)* (q <= 71 < 128), and verifies:
 *   1. Exact parity against Stage 19 (40,000 primes p ≡ 1 mod 24 above 10^8 and 10^11).
 *   2. Generalized Theorem #46 (2^((q-3)/4) | M_q => 0% additive avoidance) for
 *      q ∈ {7, 23, 47, 71} (where q ≡ 7 mod 8 and 2 generates QR_q).
 *   3. 4-scale finite-size crossover across 5,500,000 (p, q) pairs:
 *      - 10^8  : 200,000 primes (2,000,000 pairs)
 *      - 10^11 : 200,000 primes (2,000,000 pairs)
 *      - 10^14 : 100,000 primes (1,000,000 pairs)
 *      - 10^18 :  50,000 primes (  500,000 pairs)
 *
 * CLI:
 *   stage22_additive_crossover.exe <json_out> [--parity-only]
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

static const uint32_t QS[N_QS] = {7, 11, 19, 23, 31, 43, 47, 59, 67, 71};
/* For q ≡ 7 (mod 8) where 2 generates QR_q, exponent t = (q-3)/4 */
static const int THM46_T[N_QS] = {1, 0, 0, 5, 0, 0, 11, 0, 0, 17};
static const int THM46_ACTIVE[N_QS] = {1, 0, 0, 1, 0, 0, 1, 0, 0, 1};

static uint32_t g_primes[1500];
static int g_nprimes = 0;
static uint8_t g_is_comp[MAX_SMALL_P + 1];
static uint8_t g_inv[N_QS][72];
static int8_t  g_leg[N_QS][72];

static inline double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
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

static uint32_t modinv32(uint32_t a, uint32_t m) {
    int64_t t = 0, nt = 1, r = (int64_t)m, nr = (int64_t)(a % m);
    while (nr != 0) {
        int64_t q = r / nr;
        int64_t tmp = nt; nt = t - q * nt; t = tmp;
        tmp = nr; nr = r - q * nr; r = tmp;
    }
    if (r > 1) return 0;
    if (t < 0) t += (int64_t)m;
    return (uint32_t)t;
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
    /* Trial divide small primes <= 1000 for speed */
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
        g_inv[qi][0] = 0; g_leg[qi][0] = 0;
        for (uint32_t r = 1; r < q; r++) {
            g_inv[qi][r] = (uint8_t)modinv32(r, q);
            uint64_t ls = powmod64(r, (q - 1) / 2, q);
            g_leg[qi][r] = (ls == 1) ? 1 : -1;
        }
    }
}

/* Fast exact u128 bitmask DP over (Z/qZ)* (q <= 71 < 128).
 * Returns 1 iff -1 (= q-1) is reachable as prod_i ell_i^{k_i} (mod q) with |k_i| <= e_i.
 */
static inline int has_typeI_sol_mask(const Fac *facs, int nf, int qi) {
    uint32_t q = QS[qi];
    uint32_t target = q - 1;
    u128 target_bit = ((u128)1) << target;
    u128 full_mask = (((u128)1) << q) - 2; /* bits 1..q-1 */
    u128 reach = ((u128)1) << 1;

    for (int fi = 0; fi < nf; fi++) {
        uint32_t lm = (uint32_t)(facs[fi].p % (u128)q);
        uint32_t li = g_inv[qi][lm];
        int ex = facs[fi].e;

        uint32_t mults[64];
        int nm = 0;
        u128 seen = ((u128)1) << 1;
        uint32_t pf = 1, pb = 1;
        for (int k = 0; k < ex; k++) {
            pf = (pf * lm) % q;
            pb = (pb * li) % q;
            u128 bf = ((u128)1) << pf;
            if (!(seen & bf)) { seen |= bf; mults[nm++] = pf; }
            u128 bb = ((u128)1) << pb;
            if (!(seen & bb)) { seen |= bb; mults[nm++] = pb; }
        }
        if (nm == 0) continue;

        u128 nxt = reach;
        for (int mi = 0; mi < nm; mi++) {
            uint32_t m = mults[mi];
            u128 cur = reach;
            while (cur) {
                /* Extract lowest set bit r in 1..q-1 */
                uint32_t r;
                uint64_t lo = (uint64_t)cur;
                if (lo) {
                    r = (uint32_t)__builtin_ctzll(lo);
                    cur &= (cur - 1);
                } else {
                    uint64_t hi = (uint64_t)(cur >> 64);
                    r = 64U + (uint32_t)__builtin_ctzll(hi);
                    cur &= (cur - 1);
                }
                uint32_t val = (r * m) % q;
                if (val == target) return 1;
                nxt |= ((u128)1) << val;
            }
        }
        reach = nxt;
        if (reach == full_mask) return 1;
    }
    return (reach & target_bit) != 0;
}

typedef struct {
    uint64_t tot[N_QS];
    uint64_t qr_fail[N_QS];
    uint64_t add_fail[N_QS];
    uint64_t solved[N_QS];
    double lnM_sum[N_QS];
    uint64_t thm46_hits[N_QS];
    uint64_t thm46_viol[N_QS];
    uint64_t q_div_viol;
    uint64_t odd_qnr_viol;
    uint64_t pure_qr_sol_viol;
    uint64_t q7_add_viol;
} ScaleStats;

typedef struct {
    const uint64_t *primes;
    size_t n_primes;
    size_t next_idx;
    ScaleStats st[NUM_THREADS];
} WorkCtx;

static void *worker_fn(void *arg) {
    size_t tid = (size_t)arg;
    extern WorkCtx g_ctx;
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
                u128 Mq = ((u128)p * (u128)q + 1) >> 2;
                int nf = factor_Mq(Mq, facs);

                int has_q = 0;
                int omega_qnr = 0;
                int v2 = 0;
                for (int fi = 0; fi < nf; fi++) {
                    if (facs[fi].p == (u128)q) { has_q = 1; break; }
                    if (facs[fi].p == 2) v2 = facs[fi].e;
                    uint32_t rmod = (uint32_t)(facs[fi].p % (u128)q);
                    if (g_leg[qi][rmod] == -1) omega_qnr += facs[fi].e;
                }
                if (has_q) { st->q_div_viol++; continue; }
                if (omega_qnr & 1) st->odd_qnr_viol++;

                int is_pure_qr = (omega_qnr == 0);
                int sol = has_typeI_sol_mask(facs, nf, qi);
                if (is_pure_qr && sol) st->pure_qr_sol_viol++;

                st->tot[qi]++;
                st->lnM_sum[qi] += log((double)Mq);
                if (is_pure_qr) {
                    st->qr_fail[qi]++;
                } else if (!sol) {
                    st->add_fail[qi]++;
                    if (q == 7) st->q7_add_viol++;
                } else {
                    st->solved[qi]++;
                }

                /* Direct empirical check of Lean Theorem #46:
                 * q ≡ 7 mod 8, 2 generates QR_q, 2^((q-3)/4) | M_q => zero additive avoidance */
                if (!is_pure_qr && THM46_ACTIVE[qi] && v2 >= THM46_T[qi]) {
                    st->thm46_hits[qi]++;
                    if (!sol) st->thm46_viol[qi]++;
                }
            }
        }
    }
    return NULL;
}

WorkCtx g_ctx;

static uint64_t *sample_primes_1mod24(uint64_t start, size_t count) {
    uint64_t *arr = (uint64_t *)malloc(count * sizeof(uint64_t));
    if (!arr) { fprintf(stderr, "OOM primes\n"); exit(1); }
    /* Advance to first candidate ≡ 1 (mod 24) strictly > start */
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
            agg.lnM_sum[qi] += s->lnM_sum[qi];
            agg.thm46_hits[qi] += s->thm46_hits[qi];
            agg.thm46_viol[qi] += s->thm46_viol[qi];
        }
        agg.q_div_viol += s->q_div_viol;
        agg.odd_qnr_viol += s->odd_qnr_viol;
        agg.pure_qr_sol_viol += s->pure_qr_sol_viol;
        agg.q7_add_viol += s->q7_add_viol;
    }
    free(ps);
    *out_dt = now_sec() - t0;
    return agg;
}

static void write_scale_json(FILE *jf, const char *label, uint64_t start, size_t n_p,
                             const ScaleStats *s, double dt, int trailing_comma) {
    fprintf(jf, "    \"%s\": {\n", label);
    fprintf(jf, "      \"start\": %llu, \"n_primes\": %zu, \"pairs\": %zu, \"ln_ln_X\": %.4f, \"elapsed_s\": %.3f,\n",
            (unsigned long long)start, n_p, n_p * (size_t)N_QS, log(log((double)start)), dt);
    fprintf(jf, "      \"moduli\": {\n");
    for (int qi = 0; qi < N_QS; qi++) {
        double nt = (double)s->tot[qi];
        double p_qr = (double)s->qr_fail[qi] / nt;
        double p_add = (double)s->add_fail[qi] / nt;
        double p_tot = p_qr + p_add;
        double qr_share = (p_tot > 0.0) ? (p_qr / p_tot) : 0.0;
        fprintf(jf,
                "        \"%u\": {\"tot\": %llu, \"pure_QR\": %llu, \"add_avoid\": %llu, \"solved\": %llu, "
                "\"mean_lnM\": %.6f, \"P_QR\": %.8f, \"P_add\": %.8f, \"P_tot\": %.8f, \"QR_share\": %.6f, "
                "\"thm46_hits\": %llu, \"thm46_viol\": %llu}%s\n",
                QS[qi],
                (unsigned long long)s->tot[qi],
                (unsigned long long)s->qr_fail[qi],
                (unsigned long long)s->add_fail[qi],
                (unsigned long long)s->solved[qi],
                s->lnM_sum[qi] / nt,
                p_qr, p_add, p_tot, qr_share,
                (unsigned long long)s->thm46_hits[qi],
                (unsigned long long)s->thm46_viol[qi],
                (qi + 1 < N_QS) ? "," : "");
    }
    fprintf(jf, "      }\n");
    fprintf(jf, "    }%s\n", trailing_comma ? "," : "");
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <json_out> [--parity-only]\n", argv[0]);
        return 1;
    }
    const char *json_out = argv[1];
    int parity_only = (argc >= 3 && strcmp(argv[2], "--parity-only") == 0);
    init_tables();

    double t_all = now_sec();
    /* Stage 1: Exact 40k parity cohorts matching Stage 19 */
    double dt_p8 = 0, dt_p11 = 0;
    ScaleStats p8 = run_scale(100000000ULL, 40000, &dt_p8);
    ScaleStats p11 = run_scale(100000000000ULL, 40000, &dt_p11);
    printf("PARITY 40k @ 10^8 (%.2fs) | q_div=%llu odd_qnr=%llu pure_qr_sol=%llu q7_add=%llu\n",
           dt_p8, (unsigned long long)p8.q_div_viol, (unsigned long long)p8.odd_qnr_viol,
           (unsigned long long)p8.pure_qr_sol_viol, (unsigned long long)p8.q7_add_viol);
    printf("PARITY 40k @ 10^11 (%.2fs) | q_div=%llu odd_qnr=%llu pure_qr_sol=%llu q7_add=%llu\n",
           dt_p11, (unsigned long long)p11.q_div_viol, (unsigned long long)p11.odd_qnr_viol,
           (unsigned long long)p11.pure_qr_sol_viol, (unsigned long long)p11.q7_add_viol);

    if (parity_only) {
        FILE *jf = fopen(json_out, "w");
        if (!jf) return 2;
        fprintf(jf, "{\n  \"mode\": \"parity_only\",\n  \"parity\": {\n");
        write_scale_json(jf, "1e8_40k", 100000000ULL, 40000, &p8, dt_p8, 1);
        write_scale_json(jf, "1e11_40k", 100000000000ULL, 40000, &p11, dt_p11, 0);
        fprintf(jf, "  }\n}\n");
        fclose(jf);
        return 0;
    }

    /* Stage 2: Production 4-scale crossover (5,500,000 (p, q) pairs) */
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
    uint64_t g_qdiv = 0, g_odd = 0, g_pqrs = 0, g_q7 = 0, g_t46v = 0;
    uint64_t g_pairs = 0;

    for (int si = 0; si < 4; si++) {
        ss[si] = run_scale(starts[si], counts[si], &dts[si]);
        g_qdiv += ss[si].q_div_viol;
        g_odd += ss[si].odd_qnr_viol;
        g_pqrs += ss[si].pure_qr_sol_viol;
        g_q7 += ss[si].q7_add_viol;
        g_pairs += (uint64_t)counts[si] * (uint64_t)N_QS;
        for (int qi = 0; qi < N_QS; qi++) g_t46v += ss[si].thm46_viol[qi];
        printf("[%4s] %6zu primes (%7zu pairs) in %6.2fs | ln ln X = %.4f\n",
               labels[si], counts[si], counts[si] * N_QS, dts[si], log(log((double)starts[si])));
        fflush(stdout);
    }

    double tot_elapsed = now_sec() - t_all;
    printf("\n=== GLOBAL INVARIANTS (%llu pairs, %.2fs) ===\n",
           (unsigned long long)g_pairs, tot_elapsed);
    printf("  q_div=%llu odd_qnr=%llu pure_qr_sol=%llu q7_add=%llu thm46_viol=%llu\n",
           (unsigned long long)g_qdiv, (unsigned long long)g_odd,
           (unsigned long long)g_pqrs, (unsigned long long)g_q7, (unsigned long long)g_t46v);

    FILE *jf = fopen(json_out, "w");
    if (!jf) { fprintf(stderr, "Cannot write %s\n", json_out); return 2; }
    fprintf(jf, "{\n");
    fprintf(jf, "  \"stage\": 22,\n");
    fprintf(jf, "  \"total_pairs\": %llu,\n", (unsigned long long)g_pairs);
    fprintf(jf, "  \"elapsed_s\": %.3f,\n", tot_elapsed);
    fprintf(jf, "  \"invariants\": {\n");
    fprintf(jf, "    \"q_div_violations\": %llu,\n", (unsigned long long)g_qdiv);
    fprintf(jf, "    \"odd_qnr_violations\": %llu,\n", (unsigned long long)g_odd);
    fprintf(jf, "    \"pure_qr_solved_violations\": %llu,\n", (unsigned long long)g_pqrs);
    fprintf(jf, "    \"q7_add_avoid_violations\": %llu,\n", (unsigned long long)g_q7);
    fprintf(jf, "    \"theorem46_violations\": %llu\n", (unsigned long long)g_t46v);
    fprintf(jf, "  },\n");
    fprintf(jf, "  \"parity\": {\n");
    write_scale_json(jf, "1e8_40k", 100000000ULL, 40000, &p8, dt_p8, 1);
    write_scale_json(jf, "1e11_40k", 100000000000ULL, 40000, &p11, dt_p11, 0);
    fprintf(jf, "  },\n");
    fprintf(jf, "  \"scales\": {\n");
    for (int si = 0; si < 4; si++) {
        write_scale_json(jf, labels[si], starts[si], counts[si], &ss[si], dts[si], si + 1 < 4);
    }
    fprintf(jf, "  }\n}\n");
    fclose(jf);
    return (g_qdiv == 0 && g_odd == 0 && g_pqrs == 0 && g_q7 == 0 && g_t46v == 0) ? 0 : 1;
}
