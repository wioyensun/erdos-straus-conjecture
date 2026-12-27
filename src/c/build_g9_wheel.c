/* Build and Empirically Measure G_9 CRT Wheel (e.g., G_9(47) = G_8(29) * 47).
 *
 * Reuses exact verified math & Salez-7 routines from stage14_g8_1e18_engine.c:
 *   - Tonelli-Shanks + Hensel + CRT modsqrt_all
 *   - Complete Salez-7 filter generator (S_5..S_37 10/10 verified)
 *   - 16-thread parallel marking with exact 128-bit Barrett reduction
 *   - Checkpoint metrics at d <= 10^4, 10^5, 10^6, 10^7, and max_kill_d
 *
 * Usage:
 *   build_g9_wheel.exe <base_wheel_G8> <m9> <out_wheel_G9> [max_kill_d] [stats_json]
 */

#include "es_compat.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

#define WHEEL_MAGIC 0x4553573847380001ULL
#define NUM_THREADS 16
#define MAX_FILTER_Q 10000
#define MAX_DIVS 16384

static uint64_t g_primes_list[2048];
static int g_nprimes = 0;
static uint8_t g_is_comp[MAX_FILTER_Q + 1];

static inline double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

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

static int64_t gcdex(int64_t a, int64_t b, int64_t *x, int64_t *y) {
    if (b == 0) { *x = 1; *y = 0; return a; }
    int64_t x1, y1;
    int64_t g = gcdex(b, a % b, &x1, &y1);
    *x = y1; *y = x1 - (a / b) * y1;
    return g;
}

static uint64_t modinv_u64(uint64_t a, uint64_t m) {
    if (m <= 1) return 0;
    int64_t x, y;
    int64_t g = gcdex((int64_t)(a % m), (int64_t)m, &x, &y);
    if (g != 1) return 0;
    x %= (int64_t)m;
    if (x < 0) x += (int64_t)m;
    return (uint64_t)x;
}

static uint64_t chrem2(uint64_t r0, uint64_t m0, uint64_t r1, uint64_t m1) {
    uint64_t inv = modinv_u64(m0 % m1, m1);
    uint64_t diff = (r1 % m1 + m1 - r0 % m1) % m1;
    uint64_t k = (uint64_t)(((__uint128_t)diff * inv) % m1);
    return (r0 % m0) + k * m0;
}

/* Exact Barrett modulo for 2 <= d < 2^64, any 0 <= x < 2^64 */
static inline uint64_t barrett_mu(uint64_t d) {
    return (uint64_t)((((__uint128_t)1) << 64) / d);
}

static inline uint64_t fast_mod(uint64_t x, uint64_t d, uint64_t mu) {
    uint64_t q = (uint64_t)(((__uint128_t)x * mu) >> 64);
    uint64_t r = x - q * d;
    if (r >= d) r -= d;
    if (r >= d) r -= d;
    return r;
}

static int verify_barrett(void) {
    uint64_t s = 0x9E3779B97F4A7C15ULL;
    for (int i = 0; i < 10000; i++) {
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        uint64_t d = (i == 0) ? 2 : (i == 1) ? 47 : (i == 2) ? 49930309ULL : (2ULL + (s % 50000000ULL));
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        uint64_t x = (i == 0) ? UINT64_MAX : (i == 1) ? 1216302327239ULL : s;
        uint64_t mu = barrett_mu(d);
        uint64_t got = fast_mod(x, d, mu);
        uint64_t exp = x % d;
        if (got != exp) {
            fprintf(stderr, "BARRETT FAIL i=%d x=%llu d=%llu got=%llu exp=%llu\n",
                    i, (unsigned long long)x, (unsigned long long)d,
                    (unsigned long long)got, (unsigned long long)exp);
            return 0;
        }
    }
    printf("  Barrett 128-bit exact modulo self-test: 10000/10000 PASSED!\n");
    return 1;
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

static uint64_t pollard_brent(uint64_t n, uint64_t c_seed) {
    if ((n & 1) == 0) return 2;
    uint64_t c = c_seed % (n - 1); if (c == 0) c = 1;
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
            g = gcd64(q, n); k += lim;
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

typedef struct { uint64_t p; int e; } Fac;

static void factor_rec(uint64_t n, uint64_t *raw, int *cnt) {
    if (n <= 1) return;
    if (is_prime64(n)) { raw[(*cnt)++] = n; return; }
    uint64_t d = n;
    for (uint64_t c = 1; d == n; c++) d = pollard_brent(n, c);
    factor_rec(d, raw, cnt); factor_rec(n / d, raw, cnt);
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static int factor64(uint64_t n, Fac *facs) {
    uint64_t raw[64]; int rcnt = 0;
    for (int i = 0; i < g_nprimes && g_primes_list[i] <= 1000; i++) {
        uint64_t sp = g_primes_list[i];
        if (sp * sp > n) break;
        while (n % sp == 0) { raw[rcnt++] = sp; n /= sp; }
    }
    if (n > 1) {
        if (n < 1000000ULL) raw[rcnt++] = n;
        else factor_rec(n, raw, &rcnt);
    }
    if (rcnt == 0) return 0;
    qsort(raw, (size_t)rcnt, sizeof(uint64_t), cmp_u64);
    int nf = 0;
    for (int i = 0; i < rcnt; i++) {
        if (nf > 0 && facs[nf - 1].p == raw[i]) facs[nf - 1].e++;
        else facs[nf++] = (Fac){raw[i], 1};
    }
    return nf;
}

static int get_divisors(uint64_t n, uint64_t *divs) {
    Fac facs[32];
    int nf = factor64(n, facs);
    int nd = 1; divs[0] = 1;
    for (int i = 0; i < nf; i++) {
        int cur = nd; uint64_t pp = 1;
        for (int k = 1; k <= facs[i].e; k++) {
            pp *= facs[i].p;
            for (int j = 0; j < cur; j++) {
                if (nd >= MAX_DIVS) return nd;
                divs[nd++] = divs[j] * pp;
            }
        }
    }
    return nd;
}

static void init_primes(void) {
    memset(g_is_comp, 0, sizeof(g_is_comp));
    g_is_comp[0] = g_is_comp[1] = 1;
    for (uint32_t i = 2; i <= MAX_FILTER_Q; i++) {
        if (!g_is_comp[i]) {
            g_primes_list[g_nprimes++] = i;
            if ((uint64_t)i * i <= MAX_FILTER_Q) {
                for (uint32_t j = i * i; j <= MAX_FILTER_Q; j += i) g_is_comp[j] = 1;
            }
        }
    }
}

/* ---------- Tonelli-Shanks + Hensel + CRT modsqrt_all ---------- */

static uint64_t tonelli_shanks(uint64_t n, uint64_t p) {
    n %= p;
    if (n == 0) return 0;
    if (p == 2) return n;
    if (powmod64(n, (p - 1) / 2, p) != 1) return UINT64_MAX;
    if (p % 4 == 3) return powmod64(n, (p + 1) / 4, p);
    uint64_t q = p - 1; int s = 0;
    while ((q & 1) == 0) { q >>= 1; s++; }
    uint64_t z = 2;
    while (powmod64(z, (p - 1) / 2, p) != p - 1) z++;
    int m = s;
    uint64_t c = powmod64(z, q, p);
    uint64_t t = powmod64(n, q, p);
    uint64_t r = powmod64(n, (q + 1) / 2, p);
    while (t != 1) {
        uint64_t tt = t; int i = 0;
        while (tt != 1) { tt = mulmod64(tt, tt, p); i++; }
        uint64_t b = c;
        for (int j = 0; j < m - i - 1; j++) b = mulmod64(b, b, p);
        m = i; c = mulmod64(b, b, p);
        t = mulmod64(t, c, p); r = mulmod64(r, b, p);
    }
    return r;
}

static int modsqrt_odd_prime_pow(uint64_t s, uint64_t p, int e, uint64_t *out) {
    uint64_t pe = 1; for (int i = 0; i < e; i++) pe *= p;
    uint64_t sp = s % pe;
    if (sp == 0) {
        int half = (e + 1) / 2;
        uint64_t step = 1; for (int i = 0; i < half; i++) step *= p;
        int cnt = 0;
        for (uint64_t x = 0; x < pe && cnt < 256; x += step) out[cnt++] = x;
        return cnt;
    }
    int v = 0; uint64_t t = sp;
    while (t % p == 0) { t /= p; v++; }
    if (v & 1) return 0;
    uint64_t r = tonelli_shanks(t, p);
    if (r == UINT64_MAX) return 0;
    int lift_e = e - v;
    uint64_t mod = p;
    for (int cur = 1; cur < lift_e; cur++) {
        uint64_t nmod = mod * p;
        uint64_t diff = (t % nmod + nmod - mulmod64(r, r, nmod)) % nmod;
        uint64_t q = (diff / mod) % p;
        uint64_t inv2r = modinv_u64((2 * r) % p, p);
        r = (r + ((q * inv2r) % p) * mod) % nmod;
        mod = nmod;
    }
    uint64_t scale = 1; for (int i = 0; i < v / 2; i++) scale *= p;
    int cnt = 0;
    uint64_t base1 = mulmod64(r, scale, pe);
    uint64_t base2 = (pe - base1) % pe;
    for (uint64_t m_off = 0; m_off < pe / scale && cnt < 256; m_off += mod) {
        uint64_t x1 = (base1 + m_off * scale) % pe;
        uint64_t x2 = (base2 + m_off * scale) % pe;
        out[cnt++] = x1;
        if (x2 != x1 && cnt < 256) out[cnt++] = x2;
    }
    return cnt;
}

static void modsqrt_all(uint64_t s, uint64_t n, uint64_t *out, int *cnt, int max_out) {
    *cnt = 0;
    if (n <= 1) { if (n == 1) { out[0] = 0; *cnt = 1; } return; }
    s %= n;
    Fac facs[32]; int nf = factor64(n, facs);
    uint64_t cur[512], nxt[512], pr[256];
    cur[0] = 0; int ncur = 1; uint64_t cmod = 1;
    for (int i = 0; i < nf; i++) {
        uint64_t p = facs[i].p; int e = facs[i].e;
        if (p == 2) { *cnt = 0; return; }
        uint64_t pe = 1; for (int j = 0; j < e; j++) pe *= p;
        int npr = modsqrt_odd_prime_pow(s, p, e, pr);
        if (npr == 0) { *cnt = 0; return; }
        int nnxt = 0;
        for (int a = 0; a < ncur; a++) {
            for (int b = 0; b < npr; b++) {
                if (nnxt >= max_out) break;
                nxt[nnxt++] = (cmod == 1) ? pr[b] : chrem2(cur[a], cmod, pr[b], pe);
            }
        }
        memcpy(cur, nxt, (size_t)nnxt * sizeof(uint64_t));
        ncur = nnxt; cmod *= pe;
    }
    memcpy(out, cur, (size_t)ncur * sizeof(uint64_t));
    *cnt = ncur;
}

/* ---------- Salez-7 Filter Generator ---------- */

typedef void (*MarkFn)(uint32_t rem, void *ctx);

static void build_salez7_filter_cb(uint32_t m, MarkFn mark, void *ctx) {
    mark(0, ctx);
    uint64_t *D1 = (uint64_t *)malloc(MAX_DIVS * sizeof(uint64_t));
    uint64_t *D2 = (uint64_t *)malloc(MAX_DIVS * sizeof(uint64_t));
    uint64_t Q[512];
    const uint32_t T[4] = {1, 2, 3, 6};
    uint32_t u = (uint32_t)gcd64(m, 3);

    /* (1a) */
    {
        uint64_t m1 = 0;
        if (m % 4 == 3) m1 = m;
        else if (m % 3 != 0) m1 = 3ULL * m;
        if (m1 > 0) {
            uint64_t v = gcd64(m1, 3);
            uint64_t q = m1 + 1;
            int nd = get_divisors(q / 4, D1);
            for (int i = 0; i < nd; i++) {
                uint64_t b = D1[i];
                for (int j = 0; j < nd; j++) {
                    uint64_t c = D1[j];
                    if (gcd64(b, c) > 1) continue;
                    uint64_t r = mulmod64(q / c, b, m1);
                    if ((r + 1) % v != 0) continue;
                    mark((uint32_t)((m - (r % m)) % m), ctx);
                }
            }
        }
    }

    for (int ti = 0; ti < 4; ti++) {
        uint32_t t = T[ti];
        if (u == 3 && t == 3) continue;
        uint32_t v = 4 * t * u;
        uint64_t m1 = (uint64_t)t * m;
        int nd1 = get_divisors(m1, D1);

        /* (1b) & (2a) */
        for (int j = 0; j < nd1; j++) {
            uint64_t a = D1[j], b = m1 / a;
            if (b < a || gcd64(a, b) > 1) continue;
            int nd2 = get_divisors(a + b, D2);
            for (int k = 0; k < nd2; k++) {
                uint64_t E = D2[k];
                if ((E + 1) % v != 0) continue;
                mark((uint32_t)((m - (E % m)) % m), ctx);
                uint64_t invE = modinv_u64(E % m, m);
                if (invE > 0) mark((uint32_t)((m - invE) % m), ctx);
            }
        }
        /* (1c) */
        for (int j = 0; j < nd1; j++) {
            uint64_t E = D1[j];
            if ((E + 1) % 4 != 0) continue;
            uint64_t bd = m1 / E;
            if (gcd64(bd, E) > 1) continue;
            for (int k = 0; k < nd1; k++) {
                uint64_t b = D1[k];
                if (bd % b != 0) continue;
                __uint128_t s128 = (__uint128_t)E + (__uint128_t)4 * b * bd;
                if ((s128 + 1) % v != 0) continue;
                mark((uint32_t)((m - (uint32_t)(s128 % m)) % m), ctx);
            }
        }
        /* (2b) */
        for (int j = 0; j < nd1; j++) {
            uint64_t F = D1[j];
            if ((F + 1) % 4 != 0) continue;
            uint64_t bc = m1 / F;
            if (gcd64(bc, F) > 1) continue;
            uint64_t w = gcd64(4ULL * bc, 24);
            if ((F + 1) % w != 0) continue;
            for (int k = 0; k < nd1; k++) {
                uint64_t b = D1[k];
                if (bc % b != 0) continue;
                uint64_t c = bc / b;
                uint64_t invb = modinv_u64(b % F, F);
                if (invb == 0 && F > 1) continue;
                uint64_t r0 = (F > 1) ? mulmod64(c, invb, F) : 0;
                uint64_t s = (F > 1) ? chrem2(r0, F, F % (4ULL * bc), 4ULL * bc) : 0;
                if ((s + 1) % v != 0) continue;
                mark((uint32_t)((m - (s % m)) % m), ctx);
            }
        }
        /* (2c) 128-bit guarded */
        for (int j = 0; j < nd1; j++) {
            uint64_t b = D1[j];
            __uint128_t val128 = (__uint128_t)4 * b * m1 + 1;
            if (val128 >= (((__uint128_t)1) << 63)) continue;
            int nd2 = get_divisors((uint64_t)val128, D2);
            for (int k = 0; k < nd2; k++) {
                uint64_t F = D2[k];
                if ((F + 1) % v != 0) continue;
                mark((uint32_t)((m - (F % m)) % m), ctx);
            }
        }
        /* (2d) */
        for (int j = 0; j < nd1; j++) {
            uint64_t F = D1[j];
            if ((F + 1) % 4 != 0) continue;
            uint64_t cd = m1 / F;
            if (gcd64(cd, F) > 1) continue;
            uint64_t w1 = gcd64(4ULL * cd, 24);
            if ((F + 1) % w1 != 0) continue;
            uint64_t w2 = gcd64(F, 24);
            uint64_t cdf = cd % F;
            for (int k = 0; k < nd1; k++) {
                uint64_t c = D1[k];
                if (cd % c != 0) continue;
                uint64_t s2 = (F - mulmod64(4ULL * c, cdf, F)) % F;
                if ((s2 - 1) % w2 != 0) continue;
                int nq = 0;
                modsqrt_all(s2, F, Q, &nq, 512);
                for (int ni = 0; ni < nq; ni++) {
                    uint64_t m4cd = 4ULL * cd;
                    uint64_t r1 = (m4cd - (F % m4cd)) % m4cd;
                    uint64_t s = chrem2(Q[ni], F, r1, m4cd);
                    if ((s - 1) % v != 0) continue;
                    mark((uint32_t)(s % m), ctx);
                }
            }
        }
    }
    free(D1); free(D2);
}

static void mark_byte_arr(uint32_t rem, void *ctx) { ((uint8_t *)ctx)[rem] = 1; }

static void build_salez7_filter(uint32_t m, uint8_t *S) {
    memset(S, 0, m);
    build_salez7_filter_cb(m, mark_byte_arr, S);
}

static int verify_published_filters(void) {
    static const struct { uint32_t m; int cnt; uint32_t vals[12]; } pub[] = {
        { 5,  3, {0,2,3}}, { 7,  4, {0,3,5,6}}, {11,  4, {0,7,8,10}},
        {13,  5, {0,5,6,8,11}}, {17,  5, {0,10,11,12,14}}, {19,  6, {0,8,12,14,15,18}},
        {23, 10, {0,7,10,11,15,17,19,20,21,22}}, {29,  7, {0,14,18,19,21,26,27}},
        {31,  8, {0,15,22,23,24,27,29,30}}, {37,  9, {0,5,15,18,22,23,29,32,35}},
    };
    uint8_t buf[64];
    for (int i = 0; i < 10; i++) {
        uint32_t m = pub[i].m;
        build_salez7_filter(m, buf);
        int got = 0; for (uint32_t r = 0; r < m; r++) got += buf[r];
        if (got != pub[i].cnt) { fprintf(stderr, "PARITY FAIL S_%u\n", m); return 0; }
        for (int j = 0; j < pub[i].cnt; j++) {
            if (!buf[pub[i].vals[j]]) { fprintf(stderr, "PARITY FAIL S_%u missing %u\n", m, pub[i].vals[j]); return 0; }
        }
    }
    printf("  Published Salez S_5..S_37 parity check: 10/10 EXACT MATCH!\n");
    return 1;
}

static uint64_t load_wheel(const char *path, uint32_t *out_m8, uint64_t **out_R, int *out_nR) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { fprintf(stderr, "Cannot open wheel %s\n", path); exit(1); }
    uint64_t magic = 0, G = 0; uint32_t m8 = 0, nR = 0;
    if (fread(&magic, sizeof(uint64_t), 1, fp) != 1 || magic != WHEEL_MAGIC) {
        fprintf(stderr, "Bad wheel magic in %s\n", path); exit(1);
    }
    if (fread(&G, sizeof(uint64_t), 1, fp) != 1 ||
        fread(&m8, sizeof(uint32_t), 1, fp) != 1 ||
        fread(&nR, sizeof(uint32_t), 1, fp) != 1) { fprintf(stderr, "Truncated header\n"); exit(1); }
    uint64_t *R = (uint64_t *)malloc((size_t)nR * sizeof(uint64_t));
    if (!R) { fprintf(stderr, "OOM loading R\n"); exit(1); }
    if (fread(R, sizeof(uint64_t), (size_t)nR, fp) != (size_t)nR) { fprintf(stderr, "Truncated R\n"); exit(1); }
    fclose(fp);
    *out_m8 = m8; *out_R = R; *out_nR = (int)nR;
    return G;
}

/* ---------- Multithreaded Marking Worker ---------- */

typedef struct {
    const uint64_t *R;
    uint8_t *alive;
    size_t j0, j1;
    uint64_t d, mu;
    const uint8_t *Sd;
    uint64_t killed;
} MarkJob;

static void *mark_worker(void *arg) {
    MarkJob *job = (MarkJob *)arg;
    const uint64_t *R = job->R;
    uint8_t *alive = job->alive;
    const uint8_t *Sd = job->Sd;
    uint64_t d = job->d, mu = job->mu;
    uint64_t k = 0;
    size_t j1 = job->j1;
    for (size_t j = job->j0; j < j1; j++) {
        if (alive[j]) {
            uint64_t rem = fast_mod(R[j], d, mu);
            if (Sd[rem]) { alive[j] = 0; k++; }
        }
    }
    job->killed = k;
    return NULL;
}

typedef struct {
    uint64_t threshold;
    int n_divs;
    size_t n_alive;
    uint64_t cum_killed;
    double mean_gap;
    double gain_vs_g8;
    double elapsed_s;
} Checkpoint;

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <base_wheel_G8> <m9> <out_wheel_G9> [max_kill_d] [stats_json]\n", argv[0]);
        return 1;
    }
    const char *base_path = argv[1];
    uint32_t m9 = (uint32_t)strtoul(argv[2], NULL, 10);
    const char *out_path = argv[3];
    uint64_t max_kill_d = (argc >= 5) ? (uint64_t)strtoull(argv[4], NULL, 10) : 50000000ULL;
    const char *stats_path = (argc >= 6) ? argv[5] : NULL;

    double t_start = now_sec();
    init_primes();
    if (!verify_published_filters()) return 2;
    if (!verify_barrett()) return 2;

    uint32_t base_m = 0;
    uint64_t *R8 = NULL;
    int nR8 = 0;
    uint64_t G8 = load_wheel(base_path, &base_m, &R8, &nR8);
    if (G8 % m9 == 0) {
        fprintf(stderr, "FATAL: G8=%llu already divisible by m9=%u\n", (unsigned long long)G8, m9);
        return 3;
    }
    double g8_gap = (double)G8 / (double)nR8;
    printf("Loaded base wheel %s: G_8=%llu (m8=%u), |R_8|=%d, mean_gap=%.2f\n",
           base_path, (unsigned long long)G8, base_m, nR8, g8_gap);
    fflush(stdout);

    /* Build prime filter for m9 */
    uint8_t *Sm9 = (uint8_t *)malloc(m9);
    build_salez7_filter(m9, Sm9);
    uint32_t surv_vals[1024];
    int n_surv = 0;
    for (uint32_t a = 0; a < m9; a++) {
        if (!Sm9[a]) surv_vals[n_surv++] = a;
    }
    uint64_t G9 = G8 * (uint64_t)m9;
    size_t nR_init = (size_t)nR8 * (size_t)n_surv;
    printf("Lifting to G_9(%u) = %llu | |S_%u| = %u/%u (surv=%d) | initial |R_9| = %zu (%.2f MB)\n",
           m9, (unsigned long long)G9, m9, m9 - (uint32_t)n_surv, m9, n_surv,
           nR_init, (double)(nR_init * sizeof(uint64_t)) / 1e6);
    fflush(stdout);

    uint64_t *R = (uint64_t *)malloc(nR_init * sizeof(uint64_t));
    uint8_t *alive = (uint8_t *)malloc(nR_init);
    if (!R || !alive) {
        fprintf(stderr, "OOM allocating R/alive for nR_init=%zu\n", nR_init);
        return 4;
    }
    memset(alive, 1, nR_init);

    uint64_t invG = modinv_u64(G8 % m9, m9);
    size_t idx = 0;
    for (int i = 0; i < nR8; i++) {
        uint64_t r = R8[i];
        uint64_t rmod = r % m9;
        for (int s = 0; s < n_surv; s++) {
            uint64_t a = surv_vals[s];
            uint64_t diff = (a + m9 - rmod) % m9;
            uint64_t k = (diff * invG) % m9;
            R[idx++] = r + k * G8;
        }
    }
    if (idx != nR_init) { fprintf(stderr, "FATAL lift count mismatch\n"); return 5; }
    /* Spot-check CRT lift */
    for (int c = 0; c < 1000; c++) {
        size_t p = ((size_t)c * 65119ULL) % nR_init;
        size_t ri = p / (size_t)n_surv;
        size_t si = p % (size_t)n_surv;
        if (R[p] >= G9 || R[p] % G8 != R8[ri] || R[p] % m9 != surv_vals[si]) {
            fprintf(stderr, "FATAL CRT lift check failed at p=%zu\n", p);
            return 5;
        }
    }
    free(R8);
    printf("  Lift & CRT spot-check (1000/1000) done in %.2f s\n", now_sec() - t_start);
    fflush(stdout);

    /* Enumerate composite divisors d | (G9/24) with d > m9, d % m9 == 0, d <= max_kill_d */
    uint64_t divs[1024];
    int nd = get_divisors(G9 / 24ULL, divs);
    uint64_t comp_d[512];
    int n_comp = 0;
    for (int i = 0; i < nd; i++) {
        uint64_t d = divs[i];
        if (d > m9 && (d % m9) == 0 && d <= max_kill_d) {
            comp_d[n_comp++] = d;
        }
    }
    qsort(comp_d, (size_t)n_comp, sizeof(uint64_t), cmp_u64);
    printf("  Composite divisors to apply (d <= %llu): %d (total divs of G9/24 = %d)\n",
           (unsigned long long)max_kill_d, n_comp, nd);
    fflush(stdout);

    const uint64_t thresholds[5] = {10000ULL, 100000ULL, 1000000ULL, 10000000ULL, max_kill_d};
    Checkpoint cps[6];
    int n_cp = 0;
    cps[n_cp++] = (Checkpoint){
        m9, 0, nR_init, 0, (double)G9 / (double)nR_init, ((double)G9 / (double)nR_init) / g8_gap, now_sec() - t_start
    };
    int next_th = 0;
    while (next_th < 4 && thresholds[next_th] >= max_kill_d) next_th++;

    size_t cur_nR = nR_init;
    uint64_t cum_killed = 0;
    double t_mark = now_sec();
    int last_reported_di = 0;

    for (int di = 0; di < n_comp; di++) {
        uint64_t d = comp_d[di];
        /* Emit checkpoint + compact before crossing threshold */
        while (next_th < 4 && d > thresholds[next_th]) {
            size_t w = 0;
            for (size_t j = 0; j < cur_nR; j++) {
                if (alive[j]) R[w++] = R[j];
            }
            cur_nR = w;
            memset(alive, 1, cur_nR);
            double gap = (double)G9 / (double)cur_nR;
            double el = now_sec() - t_start;
            cps[n_cp++] = (Checkpoint){thresholds[next_th], di, cur_nR, cum_killed, gap, gap / g8_gap, el};
            printf("  [CKPT d <= %8llu] divs=%3d | |R_9|=%8zu | killed=%8llu | gap=%9.2f (%.3fx vs G8) | t=%.2fs\n",
                   (unsigned long long)thresholds[next_th], di, cur_nR, (unsigned long long)cum_killed, gap, gap / g8_gap, el);
            fflush(stdout);
            next_th++;
        }

        uint8_t *Sd = (uint8_t *)malloc((size_t)d);
        if (!Sd) { fprintf(stderr, "OOM Sd d=%llu\n", (unsigned long long)d); return 6; }
        build_salez7_filter((uint32_t)d, Sd);

        uint64_t mu = barrett_mu(d);
        pthread_t ths[NUM_THREADS];
        MarkJob jobs[NUM_THREADS];
        size_t chunk = (cur_nR + NUM_THREADS - 1) / NUM_THREADS;
        for (int t = 0; t < NUM_THREADS; t++) {
            size_t j0 = (size_t)t * chunk;
            size_t j1 = j0 + chunk;
            if (j0 > cur_nR) j0 = cur_nR;
            if (j1 > cur_nR) j1 = cur_nR;
            jobs[t] = (MarkJob){R, alive, j0, j1, d, mu, Sd, 0};
            pthread_create(&ths[t], NULL, mark_worker, &jobs[t]);
        }
        uint64_t dk = 0;
        for (int t = 0; t < NUM_THREADS; t++) {
            pthread_join(ths[t], NULL);
            dk += jobs[t].killed;
        }
        cum_killed += dk;
        free(Sd);

        if ((di + 1) % 30 == 0 || (d >= 10000000ULL && di + 1 - last_reported_di >= 10)) {
            printf("    ... div %3d/%d (d=%8llu): killed_this=%7llu, cum_killed=%8llu, t=%.2fs\n",
                   di + 1, n_comp, (unsigned long long)d, (unsigned long long)dk,
                   (unsigned long long)cum_killed, now_sec() - t_start);
            fflush(stdout);
            last_reported_di = di + 1;
        }
    }

    /* Final compaction */
    size_t w = 0;
    for (size_t j = 0; j < cur_nR; j++) {
        if (alive[j]) R[w++] = R[j];
    }
    cur_nR = w;
    free(alive);
    double final_gap = (double)G9 / (double)cur_nR;
    double final_gain = final_gap / g8_gap;
    double t_after_mark = now_sec();
    cps[n_cp++] = (Checkpoint){max_kill_d, n_comp, cur_nR, cum_killed, final_gap, final_gain, t_after_mark - t_start};
    printf("  [FINAL d <= %8llu] divs=%3d | |R_9|=%8zu | killed=%8llu | gap=%9.2f (%.4fx vs G8) | mark_t=%.2fs\n",
           (unsigned long long)max_kill_d, n_comp, cur_nR, (unsigned long long)cum_killed,
           final_gap, final_gain, t_after_mark - t_mark);
    fflush(stdout);

    /* Sort ascending */
    qsort(R, cur_nR, sizeof(uint64_t), cmp_u64);

    /* 10,000-element soundness spot-check */
    const uint64_t sp[8] = {5, 7, 11, 13, 17, 19, 23, 29};
    size_t stride = (cur_nR > 10000) ? (cur_nR / 10000) : 1;
    int checked = 0;
    for (size_t j = 0; j < cur_nR && checked < 10000; j += stride, checked++) {
        uint64_t r = R[j];
        if (r >= G9 || (r % 24ULL) != 1ULL || Sm9[r % m9]) {
            fprintf(stderr, "SOUNDNESS FAIL at j=%zu r=%llu\n", j, (unsigned long long)r);
            return 7;
        }
        uint64_t r8 = r % G8;
        for (int i = 0; i < 8; i++) {
            if (r8 % sp[i] == 0) {
                fprintf(stderr, "SOUNDNESS FAIL mod %llu at j=%zu r=%llu\n",
                        (unsigned long long)sp[i], j, (unsigned long long)r);
                return 7;
            }
        }
        if (j > 0 && R[j] <= R[j - 1]) {
            fprintf(stderr, "SORT/UNIQ FAIL at j=%zu\n", j);
            return 7;
        }
    }
    free(Sm9);
    printf("  Final soundness spot-check: %d/%d PASSED!\n", checked, checked);

    /* Save binary wheel */
    FILE *fp = fopen(out_path, "wb");
    if (!fp) { fprintf(stderr, "Cannot write %s\n", out_path); return 8; }
    uint64_t magic = WHEEL_MAGIC;
    uint32_t unR = (uint32_t)cur_nR;
    fwrite(&magic, sizeof(uint64_t), 1, fp);
    fwrite(&G9, sizeof(uint64_t), 1, fp);
    fwrite(&m9, sizeof(uint32_t), 1, fp);
    fwrite(&unR, sizeof(uint32_t), 1, fp);
    fwrite(R, sizeof(uint64_t), cur_nR, fp);
    fclose(fp);
    uint64_t file_bytes = 24ULL + 8ULL * (uint64_t)cur_nR;
    double total_s = now_sec() - t_start;
    printf("  Saved %s (%.2f MB, %llu bytes) | Total build time = %.2f s\n",
           out_path, (double)file_bytes / 1e6, (unsigned long long)file_bytes, total_s);
    free(R);

    if (stats_path) {
        FILE *jf = fopen(stats_path, "w");
        if (jf) {
            fprintf(jf, "{\n");
            fprintf(jf, "  \"base_wheel\": \"%s\",\n", base_path);
            fprintf(jf, "  \"G_8\": %llu,\n", (unsigned long long)G8);
            fprintf(jf, "  \"R_8\": %d,\n", nR8);
            fprintf(jf, "  \"g8_mean_gap\": %.6f,\n", g8_gap);
            fprintf(jf, "  \"m9\": %u,\n", m9);
            fprintf(jf, "  \"G_9\": %llu,\n", (unsigned long long)G9);
            fprintf(jf, "  \"S_m9_killed\": %u,\n", m9 - (uint32_t)n_surv);
            fprintf(jf, "  \"R_9_initial\": %zu,\n", nR_init);
            fprintf(jf, "  \"R_9_final\": %zu,\n", cur_nR);
            fprintf(jf, "  \"composite_killed\": %llu,\n", (unsigned long long)cum_killed);
            fprintf(jf, "  \"composite_kill_pct\": %.4f,\n", 100.0 * (double)cum_killed / (double)nR_init);
            fprintf(jf, "  \"max_kill_d\": %llu,\n", (unsigned long long)max_kill_d);
            fprintf(jf, "  \"composite_divs_applied\": %d,\n", n_comp);
            fprintf(jf, "  \"mean_gap\": %.6f,\n", final_gap);
            fprintf(jf, "  \"gain_vs_g8\": %.6f,\n", final_gain);
            fprintf(jf, "  \"wheel_file\": \"%s\",\n", out_path);
            fprintf(jf, "  \"wheel_bytes\": %llu,\n", (unsigned long long)file_bytes);
            fprintf(jf, "  \"build_wall_s\": %.4f,\n", total_s);
            fprintf(jf, "  \"checkpoints\": [\n");
            for (int i = 0; i < n_cp; i++) {
                fprintf(jf, "    {\"d_le\": %llu, \"divs\": %d, \"R_9\": %zu, \"cum_killed\": %llu, \"mean_gap\": %.4f, \"gain_vs_g8\": %.6f, \"elapsed_s\": %.3f}%s\n",
                        (unsigned long long)cps[i].threshold, cps[i].n_divs, cps[i].n_alive,
                        (unsigned long long)cps[i].cum_killed, cps[i].mean_gap, cps[i].gain_vs_g8,
                        cps[i].elapsed_s, (i + 1 < n_cp) ? "," : "");
            }
            fprintf(jf, "  ]\n");
            fprintf(jf, "}\n");
            fclose(jf);
        }
    }
    return 0;
}
