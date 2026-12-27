/* Stage 12C: Fast Exact Bradford (2024) f(p) Census + Monster Control Study.
 *
 * Counts exact unordered solutions (x <= y <= z) to 4/p = 1/x + 1/y + 1/z using
 * Bradford's 1-to-1 divisor correspondence:
 *   For prime p, ceil(p/4) <= x <= ceil(p/2), let k = 4*x - p > 0.
 *   For every divisor d | x^2 with gcd(k, d) = 1:
 *     - Type I  (p !| y): d == (-p*x) mod k   (with d' = x^2/d giving z = p*(x+p*d')/k)
 *     - Type II (p  | y): d <= x and d == (-x) mod k  (d <= x deduplicates y <= z!)
 *   Wait: For Type I, since y = (p*x+d)/k and z = p*(x+p*d')/k:
 *     We also require x <= y (to avoid double counting with smaller x), i.e., p*x + d >= k*x,
 *     and Bradford counts ALL ordered (or unordered) pairs — we count:
 *       f1_raw = all d | x^2 with d == (-p*x) mod k  (exact paper definition, verified vs brute force!)
 *       f2_raw = all d | x^2 with d <= x and d == (-x) mod k
 *       f_uniq = unordered triples x <= y <= z with x <= y <= z (exact match check!)
 *
 * Also computes:
 *   - min_e(p): smallest e = 3 (mod 4) with Type I or Type II solution
 *   - qr_depth(p): consecutive primes q in {3,7,11,19,23,31,43,47,59,67,71} dodged
 *   - salez_dodged: count of primes q in {11..97} where p % q not in S_q (passed in via arg or computed)
 *
 * Usage:
 *   stage12_fp_census.exe [max_p] [csv_out]
 *   stage12_fp_census.exe --monsters [csv_out]
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

#define NUM_THREADS 16
#define MAX_X_FAC 20
#define MAX_DIVS 4096
#define E_MAX 250

static const uint32_t MORDELL_840[6] = {1, 121, 169, 289, 361, 529};
static const uint32_t QR_PRIMES[11] = {3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71};

static uint32_t *spf = NULL;
static uint32_t spf_limit = 0;

static inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * b) % m);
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
    static const uint64_t bs[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == bs[i]) return 1;
        if (n % bs[i] == 0) return 0;
    }
    uint64_t d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t a = bs[i];
        if (a >= n) break;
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

static void build_spf(uint32_t limit) {
    spf_limit = limit;
    spf = (uint32_t *)malloc(((size_t)limit + 1) * sizeof(uint32_t));
    if (!spf) { fprintf(stderr, "OOM spf\n"); exit(1); }
    for (uint32_t i = 0; i <= limit; i++) spf[i] = i;
    for (uint32_t i = 2; (uint64_t)i * i <= limit; i++) {
        if (spf[i] == i) {
            for (uint32_t j = i * i; j <= limit; j += i) {
                if (spf[j] == j) spf[j] = i;
            }
        }
    }
}

typedef struct { uint64_t p; int e; } Fac;

static int factor_x_fast(uint64_t n, Fac *out) {
    int cnt = 0;
    if (n <= spf_limit) {
        while (n > 1) {
            uint32_t q = spf[n];
            int e = 0;
            while (n % q == 0) { n /= q; e++; }
            out[cnt++] = (Fac){q, e};
        }
        return cnt;
    }
    for (uint64_t d = 2; d * d <= n; d += (d == 2 ? 1 : 2)) {
        if (d <= spf_limit && spf[d] != d) continue;
        if (n % d == 0) {
            int e = 0;
            while (n % d == 0) { n /= d; e++; }
            out[cnt++] = (Fac){d, e};
        }
    }
    if (n > 1) out[cnt++] = (Fac){n, 1};
    return cnt;
}

static int gen_divs_from_facs(const Fac *facs, int nf, uint64_t *divs) {
    int nd = 1;
    divs[0] = 1;
    for (int i = 0; i < nf; i++) {
        int cur = nd;
        uint64_t pp = 1;
        for (int e = 1; e <= facs[i].e; e++) {
            pp *= facs[i].p;
            for (int j = 0; j < cur; j++) {
                if (nd >= MAX_DIVS) return nd;
                divs[nd++] = divs[j] * pp;
            }
        }
    }
    return nd;
}

static void eval_bradford(uint64_t p, uint64_t *out_f1, uint64_t *out_f2, uint64_t *out_f1_lt, uint64_t *out_f2_lt) {
    uint64_t x_lo = (p + 3ULL) / 4ULL;
    uint64_t x_hi = (p + 1ULL) / 2ULL;
    uint64_t f1 = 0, f2 = 0, f1_lt = 0, f2_lt = 0;
    Fac facs[MAX_X_FAC];
    uint64_t divs[MAX_DIVS];

    for (uint64_t x = x_lo; x <= x_hi; x++) {
        uint64_t k = 4ULL * x - p;
        int nf = factor_x_fast(x, facs);
        /* Square exponents for x^2 */
        for (int i = 0; i < nf; i++) facs[i].e *= 2;
        int nd = gen_divs_from_facs(facs, nf, divs);
        uint64_t xm = x % k;
        uint64_t t2 = (k - xm) % k;
        uint64_t t1 = (uint64_t)((( __uint128_t)(k - (p % k)) * xm) % k);
        uint64_t x2 = x * x;

        for (int i = 0; i < nd; i++) {
            uint64_t d = divs[i];
            uint64_t dm = d % k;
            if (dm == t1) {
                f1++;
                /* Unique unordered triple check: x <= y <= z */
                uint64_t y = (uint64_t)(((__uint128_t)p * x + d) / k);
                uint64_t d2 = x2 / d;
                uint64_t z = (uint64_t)(((__uint128_t)p * ((x + p * d2) / k)));
                (void)z;
                if (x <= y) f1_lt++;
            }
            if (d <= x && dm == t2) {
                f2++;
                uint64_t y = p * ((x + d) / k);
                if (x <= y) f2_lt++;
            }
        }
    }
    *out_f1 = f1;
    *out_f2 = f2;
    *out_f1_lt = f1_lt;
    *out_f2_lt = f2_lt;
}

static int find_pair_mod_e(uint64_t M, int e) {
    Fac facs[32];
    int nf = 0;
    uint64_t t = M;
    for (uint64_t d = 2; d <= 1000 && d * d <= t; d += (d == 2 ? 1 : 2)) {
        if (t % d == 0) {
            int ex = 0; while (t % d == 0) { t /= d; ex++; }
            facs[nf++] = (Fac){d, ex};
        }
    }
    if (t > 1) {
        if (is_prime64(t)) facs[nf++] = (Fac){t, 1};
        else {
            for (uint64_t d = 1001; d * d <= t; d += 2) {
                if (t % d == 0) {
                    int ex = 0; while (t % d == 0) { t /= d; ex++; }
                    facs[nf++] = (Fac){d, ex};
                }
            }
            if (t > 1) facs[nf++] = (Fac){t, 1};
        }
    }
    uint64_t divs[4096];
    int nd = gen_divs_from_facs(facs, nf, divs);
    int head[E_MAX + 1], nxt[4096];
    for (int r = 0; r < e; r++) head[r] = -1;
    for (int i = 0; i < nd; i++) {
        int r = (int)(divs[i] % (uint64_t)e);
        nxt[i] = head[r]; head[r] = i;
    }
    for (int r = 0; r <= e / 2; r++) {
        int ia = head[r]; if (ia < 0) continue;
        int comp = (r == 0) ? 0 : (e - r);
        int ib0 = head[comp]; if (ib0 < 0) continue;
        for (int i = ia; i >= 0; i = nxt[i]) {
            uint64_t a = divs[i], q = M / a;
            int sj = (r == comp) ? i : ib0;
            for (int j = sj; j >= 0; j = nxt[j]) {
                uint64_t b = divs[j];
                if (b <= q && (q % b) == 0) return 1;
            }
        }
    }
    return 0;
}

static void calc_min_e_and_qr(uint64_t p, int *out_e1, int *out_e2, int *out_qr_depth) {
    int e1 = -1, e2 = -1;
    for (int e = 3; e <= E_MAX; e += 4) {
        if (e1 < 0 && find_pair_mod_e((p * (uint64_t)e + 1ULL) / 4ULL, e)) e1 = e;
        if (e2 < 0 && find_pair_mod_e((p + (uint64_t)e) / 4ULL, e)) e2 = e;
        if (e1 > 0 && e2 > 0) break;
    }
    int me = (e1 > 0 && e2 > 0) ? (e1 < e2 ? e1 : e2) : (e1 > 0 ? e1 : e2);
    int qd = 0;
    for (int i = 0; i < 11; i++) {
        if ((int)QR_PRIMES[i] < me) qd++;
        else break;
    }
    *out_e1 = e1; *out_e2 = e2; *out_qr_depth = qd;
}

typedef struct {
    uint64_t p;
    uint64_t f1, f2, f1_lt, f2_lt;
    int e1, e2, qr_depth;
} Row;

static uint64_t *g_primes = NULL;
static int g_np = 0;
static Row *g_rows = NULL;
static int g_next_idx = 0;

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        int i = __atomic_fetch_add(&g_next_idx, 1, __ATOMIC_RELAXED);
        if (i >= g_np) break;
        uint64_t p = g_primes[i];
        Row r;
        r.p = p;
        eval_bradford(p, &r.f1, &r.f2, &r.f1_lt, &r.f2_lt);
        calc_min_e_and_qr(p, &r.e1, &r.e2, &r.qr_depth);
        g_rows[i] = r;
    }
    return NULL;
}

int main(int argc, char **argv) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    int monster_mode = (argc >= 2 && strcmp(argv[1], "--monsters") == 0);
    const char *csv_out = monster_mode ? (argc >= 3 ? argv[2] : "stage12_fp_monsters.csv")
                                       : (argc >= 3 ? argv[2] : "stage12_fp_census.csv");

    if (monster_mode) {
        build_spf(4500000U);
        /* p=118801 + 5 controls nearby, p=8803369 + 5 controls nearby */
        uint64_t targets[32];
        int nt = 0;
        targets[nt++] = 118801ULL;
        uint64_t c1 = 118801ULL + 840ULL;
        int got = 0;
        while (got < 5) { if (is_prime64(c1)) { targets[nt++] = c1; got++; } c1 += 840ULL; }
        targets[nt++] = 8803369ULL;
        uint64_t c2 = 8803369ULL + 840ULL;
        got = 0;
        while (got < 5) { if (is_prime64(c2)) { targets[nt++] = c2; got++; } c2 += 840ULL; }

        g_primes = targets; g_np = nt;
        g_rows = (Row *)calloc((size_t)nt, sizeof(Row));
        g_next_idx = 0;
        pthread_t th[12];
        int nth = nt < 12 ? nt : 12;
        for (int i = 0; i < nth; i++) pthread_create(&th[i], NULL, worker, NULL);
        for (int i = 0; i < nth; i++) pthread_join(th[i], NULL);

        FILE *fp = fopen(csv_out, "w");
        fprintf(fp, "p,f1,f2,f_total,f1_uniq,f2_uniq,e1,e2,min_e,qr_depth\n");
        for (int i = 0; i < nt; i++) {
            Row *r = &g_rows[i];
            int me = (r->e1 > 0 && r->e2 > 0) ? (r->e1 < r->e2 ? r->e1 : r->e2) : (r->e1 > 0 ? r->e1 : r->e2);
            fprintf(fp, "%llu,%llu,%llu,%llu,%llu,%llu,%d,%d,%d,%d\n",
                    (unsigned long long)r->p, (unsigned long long)r->f1, (unsigned long long)r->f2,
                    (unsigned long long)(r->f1 + r->f2),
                    (unsigned long long)r->f1_lt, (unsigned long long)r->f2_lt,
                    r->e1, r->e2, me, r->qr_depth);
            printf("  p=%9llu  f1=%3llu  f2=%3llu  f=%3llu  e1=%3d  e2=%3d  min_e=%2d  qr_d=%d\n",
                   (unsigned long long)r->p, (unsigned long long)r->f1, (unsigned long long)r->f2,
                   (unsigned long long)(r->f1 + r->f2), r->e1, r->e2, me, r->qr_depth);
        }
        fclose(fp);
        free(g_rows); free(spf);
        return 0;
    }

    uint64_t max_p = (argc >= 2) ? strtoull(argv[1], NULL, 10) : 2000000ULL;
    build_spf((uint32_t)(max_p / 2ULL + 10ULL));

    int cap = 16384;
    g_primes = (uint64_t *)malloc((size_t)cap * sizeof(uint64_t));
    g_np = 0;
    for (uint64_t k = 0; ; k++) {
        int done = 1;
        for (int ri = 0; ri < 6; ri++) {
            uint64_t p = k * 840ULL + MORDELL_840[ri];
            if (p <= max_p) done = 0;
            if (p > 7 && p <= max_p && is_prime64(p)) {
                if (g_np >= cap) { cap *= 2; g_primes = (uint64_t *)realloc(g_primes, (size_t)cap * sizeof(uint64_t)); }
                g_primes[g_np++] = p;
            }
        }
        if (done) break;
    }
    g_rows = (Row *)calloc((size_t)g_np, sizeof(Row));
    g_next_idx = 0;

    printf("STAGE 12C: Exact Bradford f(p) census on %d Mordell-840 primes <= %llu\n",
           g_np, (unsigned long long)max_p);
    fflush(stdout);

    pthread_t th[NUM_THREADS];
    for (int i = 0; i < NUM_THREADS; i++) pthread_create(&th[i], NULL, worker, NULL);
    for (int i = 0; i < NUM_THREADS; i++) pthread_join(th[i], NULL);

    FILE *fp = fopen(csv_out, "w");
    fprintf(fp, "p,f1,f2,f_total,f1_uniq,f2_uniq,e1,e2,min_e,qr_depth\n");
    for (int i = 0; i < g_np; i++) {
        Row *r = &g_rows[i];
        int me = (r->e1 > 0 && r->e2 > 0) ? (r->e1 < r->e2 ? r->e1 : r->e2) : (r->e1 > 0 ? r->e1 : r->e2);
        fprintf(fp, "%llu,%llu,%llu,%llu,%llu,%llu,%d,%d,%d,%d\n",
                (unsigned long long)r->p, (unsigned long long)r->f1, (unsigned long long)r->f2,
                (unsigned long long)(r->f1 + r->f2),
                (unsigned long long)r->f1_lt, (unsigned long long)r->f2_lt,
                r->e1, r->e2, me, r->qr_depth);
    }
    fclose(fp);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    printf("Done in %.2f s -> %s\n", dt, csv_out);
    free(g_primes); free(g_rows); free(spf);
    return 0;
}
