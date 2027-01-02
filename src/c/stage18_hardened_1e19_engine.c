/* Stage 18: Hardened 10^19 G_9(31)/G_9(47) Engine with Density-Ranked Stage A + 4-Way Fused Word-OR.
 *
 * Upgrades over Stage 14:
 *   1. Wheel-agnostic shard-slice loading (es_fseek64) + skips any prime q with G % q == 0.
 *   2. Density-ranked Stage A selection: sorts all q <= q_pool (G % q != 0) by |S_q|/q
 *      descending, picks top n_sieve for Stage A (Word-OR), and places the rest + (q_pool, q_casc]
 *      into Stage B (cascade). Sorts Stage A ascending by q so 4-tuples have similar periods.
 *   3. 4-Way Fused Word-OR (sieve_chunk_fused4): fuses 4 local bit-patterns per pass
 *      (first group stores directly without memset; remaining groups OR in registers with
 *      __restrict__ pointers for AVX2 vpor auto-vectorization).
 *   4. Hardened 10^19 arithmetic (128-bit Pollard-Brent step and is_square64 check),
 *      per-residue prep timing breakdown, and 2-chunk 50-residue fused parity self-test.
 *
 * Usage:
 *   stage18_hardened_1e19_engine.exe --run <N_max> <wheel_file> <n_sieve> <q_pool> <q_cascade> <r_start> <r_end> <json_out>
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
#define CHUNK_WORDS 2048ULL
#define CHUNK_K (CHUNK_WORDS * 64ULL)  /* 131,072 bits = 16 KB L1D-locked */
#define E_MAX 4000
#define MAX_DIVS 16384
#define TOP_K 20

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

static inline int is_square64(uint64_t n) {
    static const uint64_t m64 = 0x0202021202030213ULL;
    if (!((m64 >> (n & 63ULL)) & 1ULL)) return 0;
    uint64_t s = (uint64_t)sqrtl((long double)n);
    while (((__uint128_t)(s + 1ULL) * (s + 1ULL)) <= n) s++;
    while (((__uint128_t)s * s) > n) s--;
    return ((__uint128_t)s * s == n);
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
        for (uint64_t i = 0; i < r; i++) y = (uint64_t)(((__uint128_t)y * y + c) % n);
        uint64_t k = 0;
        while (k < r && g == 1) {
            ys = y;
            uint64_t lim = (r - k < 128) ? (r - k) : 128;
            for (uint64_t i = 0; i < lim; i++) {
                y = (uint64_t)(((__uint128_t)y * y + c) % n);
                uint64_t diff = (x > y) ? (x - y) : (y - x);
                q = mulmod64(q, diff, n);
            }
            g = gcd64(q, n); k += lim;
        }
        r <<= 1;
    }
    if (g == n) {
        do {
            ys = (uint64_t)(((__uint128_t)ys * ys + c) % n);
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

/* ---------- Witness Solver (10^19-safe Type II + guarded Type I) ---------- */

typedef struct { int e; uint64_t a, b, c, d; } Witness;

static int find_pair_mod_e(uint64_t M, int e, Witness *w) {
    uint64_t divs[MAX_DIVS];
    int nd = get_divisors(M, divs);
    int head[E_MAX + 1], nxt[MAX_DIVS];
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
                if (b <= q && (q % b) == 0) {
                    uint64_t a0 = (a <= b) ? a : b, b0 = (a <= b) ? b : a;
                    w->e = e; w->a = a0; w->b = b0; w->d = q / b; w->c = (a0 + b0) / (uint64_t)e;
                    return 1;
                }
            }
        }
    }
    return 0;
}

static int verify_witness_128(uint64_t p, const Witness *w, int wtype) {
    if (p == 0 || w->e <= 0 || w->a == 0 || w->b == 0 || w->c == 0 || w->d == 0) return 0;
    if ((__uint128_t)w->a + (__uint128_t)w->b != (__uint128_t)w->c * (__uint128_t)w->e) return 0;
    __uint128_t lhs = (__uint128_t)4 * (__uint128_t)w->a * (__uint128_t)w->b;
    /* Check lhs * d == rhs safely without 128-bit wrap: lhs <= 2^66, d <= 2^64, use division guard */
    __uint128_t rhs = (wtype == 1)
        ? ((__uint128_t)p * (__uint128_t)w->e + 1ULL)
        : ((__uint128_t)p + (__uint128_t)w->e);
    if (lhs == 0 || (rhs % lhs) != 0) return 0;
    return (rhs / lhs) == (__uint128_t)w->d;
}

static int solve_es_prime(uint64_t p, Witness *wit, int *wtype) {
    for (int e = 3; e <= E_MAX; e += 4) {
        __uint128_t Ke128 = ((__uint128_t)p + (uint64_t)e) / 4ULL;
        if (Ke128 <= (__uint128_t)UINT64_MAX) {
            if (find_pair_mod_e((uint64_t)Ke128, e, wit)) {
                *wtype = 2;
                if (!verify_witness_128(p, wit, 2)) {
                    fprintf(stderr, "FATAL WITNESS ASSERT FAIL (Type II) p=%llu e=%d\n",
                            (unsigned long long)p, e);
                    exit(99);
                }
                return 1;
            }
        }
        __uint128_t Me128 = ((__uint128_t)p * (uint64_t)e + 1ULL) / 4ULL;
        if (Me128 <= (__uint128_t)UINT64_MAX) {
            if (find_pair_mod_e((uint64_t)Me128, e, wit)) {
                *wtype = 1;
                if (!verify_witness_128(p, wit, 1)) {
                    fprintf(stderr, "FATAL WITNESS ASSERT FAIL (Type I) p=%llu e=%d\n",
                            (unsigned long long)p, e);
                    exit(99);
                }
                return 1;
            }
        }
    }
    return 0;
}

/* ---------- Wheel Shard-Slice Loader (es_fseek64) ---------- */

static uint64_t load_wheel_slice(const char *path, int req_start, int req_end,
                                 uint32_t *out_m_last, int *out_nR_total,
                                 int *out_r_start, int *out_r_end,
                                 uint64_t **out_R_slice) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { fprintf(stderr, "Cannot open wheel %s\n", path); exit(1); }
    uint64_t magic = 0, G = 0; uint32_t m_last = 0, nR_u32 = 0;
    if (fread(&magic, sizeof(uint64_t), 1, fp) != 1 || magic != WHEEL_MAGIC) {
        fprintf(stderr, "Bad wheel magic in %s\n", path); exit(1);
    }
    if (fread(&G, sizeof(uint64_t), 1, fp) != 1 ||
        fread(&m_last, sizeof(uint32_t), 1, fp) != 1 ||
        fread(&nR_u32, sizeof(uint32_t), 1, fp) != 1) {
        fprintf(stderr, "Truncated header\n"); exit(1);
    }
    int nR = (int)nR_u32;
    int r0 = (req_start < 0) ? 0 : req_start;
    int r1 = (req_end <= 0 || req_end > nR) ? nR : req_end;
    if (r0 >= r1) { fprintf(stderr, "Bad range [%d,%d) for nR=%d\n", r0, r1, nR); exit(1); }
    int n_slice = r1 - r0;
    int64_t offset = 24LL + 8LL * (int64_t)r0;
    if (es_fseek64(fp, offset, SEEK_SET) != 0) {
        fprintf(stderr, "Seek failed offset=%lld\n", (long long)offset); exit(1);
    }
    uint64_t *R = (uint64_t *)malloc((size_t)n_slice * sizeof(uint64_t));
    if (!R) { fprintf(stderr, "OOM allocating slice %d\n", n_slice); exit(1); }
    if (fread(R, sizeof(uint64_t), (size_t)n_slice, fp) != (size_t)n_slice) {
        fprintf(stderr, "Truncated R slice\n"); exit(1);
    }
    fclose(fp);
    *out_m_last = m_last; *out_nR_total = nR;
    *out_r_start = r0; *out_r_end = r1;
    *out_R_slice = R;
    return G;
}

/* ---------- Density-Ranked Filters & 4-Way Fused Word-OR ---------- */

typedef struct {
    uint32_t q;
    uint32_t invG;
    uint8_t *S;
    uint64_t *base_pat;  /* length 2*q + 2 words */
    double density;
} PrimeFilter;

static PrimeFilter *g_sieve_pf = NULL;
static int g_n_sieve_pf = 0;
static PrimeFilter *g_casc_pf = NULL;
static int g_n_casc_pf = 0;
static uint32_t g_max_sieve_q = 0;

static int cmp_pf_desc(const void *a, const void *b) {
    const PrimeFilter *x = (const PrimeFilter *)a, *y = (const PrimeFilter *)b;
    return (y->density > x->density) - (y->density < x->density);
}

static int cmp_pf_q_asc(const void *a, const void *b) {
    const PrimeFilter *x = (const PrimeFilter *)a, *y = (const PrimeFilter *)b;
    return (x->q > y->q) - (x->q < y->q);
}

static void build_base_pattern(uint32_t q, uint64_t G, const uint8_t *S, uint64_t *base_q) {
    memset(base_q, 0, (size_t)(2 * q + 2) * sizeof(uint64_t));
    uint32_t g_mod = (uint32_t)(G % q);
    uint64_t total_bits = 64ULL * (uint64_t)q;
    uint32_t rem = 0;
    for (uint64_t u = 0; u < total_bits; u++) {
        if (S[rem]) base_q[u >> 6] |= (1ULL << (u & 63));
        rem += g_mod;
        if (rem >= q) rem -= q;
    }
    for (uint32_t w = 0; w < q + 2; w++) base_q[q + w] = base_q[w];
}

static inline void build_local_pattern(uint32_t q, uint32_t invG, const uint64_t *base_q,
                                       uint64_t r0, uint64_t *local_q) {
    uint32_t shift = (uint32_t)(((uint64_t)(r0 % q) * invG) % q);
    uint32_t woff = shift >> 6;
    uint32_t boff = shift & 63;
    const uint64_t *bp = base_q + woff;
    if (boff == 0) {
        memcpy(local_q, bp, (size_t)q * sizeof(uint64_t));
    } else {
        uint32_t invb = 64U - boff;
        for (uint32_t w = 0; w < q; w++) {
            local_q[w] = (bp[w] >> boff) | (bp[w + 1] << invb);
        }
    }
}

static inline void apply_pat_copy(uint64_t * __restrict__ dst, const uint64_t * __restrict__ pat,
                                  uint32_t q, uint32_t *pos, uint64_t n_words) {
    uint64_t w = 0; uint32_t p = *pos;
    while (w < n_words) {
        uint64_t take = (uint64_t)(q - p);
        if (take > n_words - w) take = n_words - w;
        memcpy(dst + w, pat + p, (size_t)take * sizeof(uint64_t));
        w += take; p += (uint32_t)take;
        if (p == q) p = 0;
    }
    *pos = p;
}

static inline void apply_pat_or(uint64_t * __restrict__ dst, const uint64_t * __restrict__ pat,
                                uint32_t q, uint32_t *pos, uint64_t n_words) {
    uint64_t w = 0; uint32_t p = *pos;
    while (w < n_words) {
        uint64_t take = (uint64_t)(q - p);
        if (take > n_words - w) take = n_words - w;
        uint64_t * __restrict__ dptr = dst + w;
        const uint64_t * __restrict__ sptr = pat + p;
        for (uint64_t t = 0; t < take; t++) dptr[t] |= sptr[t];
        w += take; p += (uint32_t)take;
        if (p == q) p = 0;
    }
    *pos = p;
}

static inline void apply_pat4_store(uint64_t * __restrict__ dst,
                                    const uint64_t * __restrict__ pat0, uint32_t q0, uint32_t *pos0,
                                    const uint64_t * __restrict__ pat1, uint32_t q1, uint32_t *pos1,
                                    const uint64_t * __restrict__ pat2, uint32_t q2, uint32_t *pos2,
                                    const uint64_t * __restrict__ pat3, uint32_t q3, uint32_t *pos3,
                                    uint64_t n_words) {
    uint64_t w = 0;
    uint32_t p0 = *pos0, p1 = *pos1, p2 = *pos2, p3 = *pos3;
    while (w < n_words) {
        uint64_t take = n_words - w;
        uint64_t r0 = q0 - p0, r1 = q1 - p1, r2 = q2 - p2, r3 = q3 - p3;
        if (r0 < take) take = r0;
        if (r1 < take) take = r1;
        if (r2 < take) take = r2;
        if (r3 < take) take = r3;
        uint64_t * __restrict__ dptr = dst + w;
        const uint64_t * __restrict__ s0 = pat0 + p0;
        const uint64_t * __restrict__ s1 = pat1 + p1;
        const uint64_t * __restrict__ s2 = pat2 + p2;
        const uint64_t * __restrict__ s3 = pat3 + p3;
        for (uint64_t t = 0; t < take; t++) {
            dptr[t] = (s0[t] | s1[t]) | (s2[t] | s3[t]);
        }
        w += take;
        p0 += (uint32_t)take; if (p0 == q0) p0 = 0;
        p1 += (uint32_t)take; if (p1 == q1) p1 = 0;
        p2 += (uint32_t)take; if (p2 == q2) p2 = 0;
        p3 += (uint32_t)take; if (p3 == q3) p3 = 0;
    }
    *pos0 = p0; *pos1 = p1; *pos2 = p2; *pos3 = p3;
}

static inline void apply_pat4_or(uint64_t * __restrict__ dst,
                                 const uint64_t * __restrict__ pat0, uint32_t q0, uint32_t *pos0,
                                 const uint64_t * __restrict__ pat1, uint32_t q1, uint32_t *pos1,
                                 const uint64_t * __restrict__ pat2, uint32_t q2, uint32_t *pos2,
                                 const uint64_t * __restrict__ pat3, uint32_t q3, uint32_t *pos3,
                                 uint64_t n_words) {
    uint64_t w = 0;
    uint32_t p0 = *pos0, p1 = *pos1, p2 = *pos2, p3 = *pos3;
    while (w < n_words) {
        uint64_t take = n_words - w;
        uint64_t r0 = q0 - p0, r1 = q1 - p1, r2 = q2 - p2, r3 = q3 - p3;
        if (r0 < take) take = r0;
        if (r1 < take) take = r1;
        if (r2 < take) take = r2;
        if (r3 < take) take = r3;
        uint64_t * __restrict__ dptr = dst + w;
        const uint64_t * __restrict__ s0 = pat0 + p0;
        const uint64_t * __restrict__ s1 = pat1 + p1;
        const uint64_t * __restrict__ s2 = pat2 + p2;
        const uint64_t * __restrict__ s3 = pat3 + p3;
        for (uint64_t t = 0; t < take; t++) {
            dptr[t] |= (s0[t] | s1[t]) | (s2[t] | s3[t]);
        }
        w += take;
        p0 += (uint32_t)take; if (p0 == q0) p0 = 0;
        p1 += (uint32_t)take; if (p1 == q1) p1 = 0;
        p2 += (uint32_t)take; if (p2 == q2) p2 = 0;
        p3 += (uint32_t)take; if (p3 == q3) p3 = 0;
    }
    *pos0 = p0; *pos1 = p1; *pos2 = p2; *pos3 = p3;
}

static inline void sieve_chunk_fused4(uint64_t * __restrict__ bits,
                                      uint64_t **local_pats, uint32_t *pos_q,
                                      int nf, uint64_t n_words) {
    if (nf == 0) {
        memset(bits, 0, (size_t)n_words * sizeof(uint64_t));
        return;
    }
    int fi = 0;
    if (nf >= 4) {
        apply_pat4_store(bits,
                         local_pats[0], g_sieve_pf[0].q, &pos_q[0],
                         local_pats[1], g_sieve_pf[1].q, &pos_q[1],
                         local_pats[2], g_sieve_pf[2].q, &pos_q[2],
                         local_pats[3], g_sieve_pf[3].q, &pos_q[3],
                         n_words);
        fi = 4;
        for (; fi + 3 < nf; fi += 4) {
            apply_pat4_or(bits,
                          local_pats[fi],     g_sieve_pf[fi].q,     &pos_q[fi],
                          local_pats[fi + 1], g_sieve_pf[fi + 1].q, &pos_q[fi + 1],
                          local_pats[fi + 2], g_sieve_pf[fi + 2].q, &pos_q[fi + 2],
                          local_pats[fi + 3], g_sieve_pf[fi + 3].q, &pos_q[fi + 3],
                          n_words);
        }
    } else {
        apply_pat_copy(bits, local_pats[0], g_sieve_pf[0].q, &pos_q[0], n_words);
        fi = 1;
    }
    for (; fi < nf; fi++) {
        apply_pat_or(bits, local_pats[fi], g_sieve_pf[fi].q, &pos_q[fi], n_words);
    }
}

static int verify_word_or_parity(uint64_t G, const uint64_t *R_slice, int n_slice) {
    int nf = g_n_sieve_pf;
    uint64_t *bits = (uint64_t *)es_aligned_malloc(CHUNK_WORDS * sizeof(uint64_t), 64);
    uint64_t *ref  = (uint64_t *)es_aligned_malloc(CHUNK_WORDS * sizeof(uint64_t), 64);
    uint64_t **local_pats = (uint64_t **)malloc((size_t)(nf > 0 ? nf : 1) * sizeof(uint64_t *));
    uint32_t *pos_q = (uint32_t *)malloc((size_t)(nf > 0 ? nf : 1) * sizeof(uint32_t));
    for (int fi = 0; fi < nf; fi++) {
        local_pats[fi] = (uint64_t *)es_aligned_malloc(((size_t)g_sieve_pf[fi].q + 4) * sizeof(uint64_t), 64);
    }

    int step = (n_slice > 50) ? (n_slice / 50) : 1;
    int checked = 0;
    for (int ri = 0; ri < n_slice && checked < 50; ri += step, checked++) {
        uint64_t r0 = R_slice[ri];
        for (int fi = 0; fi < nf; fi++) {
            build_local_pattern(g_sieve_pf[fi].q, g_sieve_pf[fi].invG,
                                g_sieve_pf[fi].base_pat, r0, local_pats[fi]);
            pos_q[fi] = 0;
        }
        /* Check 2 consecutive chunks per residue to verify pos_q wrap & advancement */
        for (int chk = 0; chk < 2; chk++) {
            uint64_t k_base = (uint64_t)chk * CHUNK_K;
            sieve_chunk_fused4(bits, local_pats, pos_q, nf, CHUNK_WORDS);
            memset(ref, 0, CHUNK_WORDS * sizeof(uint64_t));
            for (int fi = 0; fi < nf; fi++) {
                uint32_t q = g_sieve_pf[fi].q;
                const uint8_t *S = g_sieve_pf[fi].S;
                uint32_t gmod = (uint32_t)(G % q);
                uint32_t rem = (uint32_t)(((uint64_t)(r0 % q) + ((k_base % q) * gmod)) % q);
                for (uint64_t k = 0; k < CHUNK_K; k++) {
                    if (S[rem]) ref[k >> 6] |= (1ULL << (k & 63));
                    rem += gmod;
                    if (rem >= q) rem -= q;
                }
            }
            if (memcmp(bits, ref, CHUNK_WORDS * sizeof(uint64_t)) != 0) {
                fprintf(stderr, "FUSED4 WORD-OR PARITY FAIL at ri=%d chk=%d r0=%llu!\n",
                        ri, chk, (unsigned long long)r0);
                return 0;
            }
        }
    }
    for (int fi = 0; fi < nf; fi++) es_aligned_free(local_pats[fi]);
    free(local_pats); free(pos_q);
    es_aligned_free(bits); es_aligned_free(ref);
    printf("  4-Way Fused Word-OR parity self-test: %d/%d residues (x2 chunks) BIT-FOR-BIT EXACT!\n", checked, checked);
    return 1;
}

/* ---------- Multithreaded Worker ---------- */

typedef struct { uint64_t p; int min_e; int type; Witness w; } SurvRec;

typedef struct {
    uint64_t n_max, G;
    const uint64_t *R_slice;
    int n_slice;
    uint64_t q_cascade;
    int dump_witnesses;
    int next_ri, done_ri, next_pct;
    double t_sieve_start;
} Shared;

static void insert_top(SurvRec *arr, int *cnt, const SurvRec *rec) {
    if (*cnt == TOP_K) {
        if (rec->min_e < arr[TOP_K - 1].min_e ||
            (rec->min_e == arr[TOP_K - 1].min_e && rec->p >= arr[TOP_K - 1].p)) return;
    }
    int pos = (*cnt < TOP_K) ? (*cnt)++ : (TOP_K - 1);
    arr[pos] = *rec;
    while (pos > 0 && (arr[pos].min_e > arr[pos - 1].min_e ||
                       (arr[pos].min_e == arr[pos - 1].min_e && arr[pos].p < arr[pos - 1].p))) {
        SurvRec t = arr[pos]; arr[pos] = arr[pos - 1]; arr[pos - 1] = t; pos--;
    }
}

typedef struct {
    Shared *sh;
    uint64_t raw_cands, squares_skipped, after_casc, primes_solved, unresolved;
    double t_prep, t_sieve, t_casc, t_solve;
    SurvRec top[TOP_K];
    int n_top;
    SurvRec *all_wits;
    size_t n_all_wits, cap_all_wits;
} WorkerArg;

static void *sieve_worker(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    Shared *sh = wa->sh;
    uint64_t G = sh->G, n_max = sh->n_max, q_casc = sh->q_cascade;
    int nf = g_n_sieve_pf;
    int total_r = sh->n_slice;

    uint64_t *bits = (uint64_t *)es_aligned_malloc(CHUNK_WORDS * sizeof(uint64_t), 64);
    uint64_t **local_pats = (uint64_t **)malloc((size_t)(nf > 0 ? nf : 1) * sizeof(uint64_t *));
    uint32_t *pos_q = (uint32_t *)malloc((size_t)(nf > 0 ? nf : 1) * sizeof(uint32_t));
    for (int fi = 0; fi < nf; fi++) {
        local_pats[fi] = (uint64_t *)es_aligned_malloc(((size_t)g_sieve_pf[fi].q + 4) * sizeof(uint64_t), 64);
    }

    for (;;) {
        int ri = __atomic_fetch_add(&sh->next_ri, 1, __ATOMIC_RELAXED);
        if (ri >= total_r) break;
        uint64_t r0 = sh->R_slice[ri];
        if (r0 <= n_max) {
            uint64_t total_k = (n_max - r0) / G + 1ULL;
            double tp0 = now_sec();
            for (int fi = 0; fi < nf; fi++) {
                build_local_pattern(g_sieve_pf[fi].q, g_sieve_pf[fi].invG,
                                    g_sieve_pf[fi].base_pat, r0, local_pats[fi]);
                pos_q[fi] = 0;
            }
            wa->t_prep += now_sec() - tp0;

            for (uint64_t k0 = 0; k0 < total_k; k0 += CHUNK_K) {
                uint64_t k_len = (k0 + CHUNK_K <= total_k) ? CHUNK_K : (total_k - k0);
                uint64_t n_words = (k_len + 63ULL) >> 6;
                double t0 = now_sec();
                sieve_chunk_fused4(bits, local_pats, pos_q, nf, n_words);
                if (k_len < n_words * 64ULL) {
                    bits[n_words - 1] |= ~((1ULL << (k_len & 63ULL)) - 1ULL);
                }
                double t1 = now_sec();
                wa->t_sieve += t1 - t0;

                for (uint64_t wi = 0; wi < n_words; wi++) {
                    uint64_t w = ~bits[wi];
                    while (w) {
                        int b = __builtin_ctzll(w); w &= w - 1ULL;
                        uint64_t k = k0 + (wi << 6) + (uint64_t)b;
                        uint64_t n = r0 + k * G;
                        if (n <= q_casc || n > n_max) continue;
                        wa->raw_cands++;

                        double tc0 = now_sec();
                        int trapped = 0;
                        int first_n = (g_n_casc_pf < 16) ? g_n_casc_pf : 16;
                        for (int ci = 0; ci < first_n; ci++) {
                            if (g_casc_pf[ci].S[n % g_casc_pf[ci].q]) { trapped = 1; break; }
                        }
                        if (trapped) { wa->t_casc += now_sec() - tc0; continue; }
                        if (is_square64(n)) { wa->squares_skipped++; wa->t_casc += now_sec() - tc0; continue; }
                        for (int ci = first_n; ci < g_n_casc_pf; ci++) {
                            if (g_casc_pf[ci].S[n % g_casc_pf[ci].q]) { trapped = 1; break; }
                        }
                        wa->t_casc += now_sec() - tc0;
                        if (trapped) continue;
                        wa->after_casc++;

                        double ts0 = now_sec();
                        if (!is_prime64(n)) { wa->t_solve += now_sec() - ts0; continue; }
                        wa->primes_solved++;
                        Witness wit = {0}; int wtype = 0;
                        int ok = solve_es_prime(n, &wit, &wtype);
                        wa->t_solve += now_sec() - ts0;
                        if (!ok) {
                            wa->unresolved++;
                            fprintf(stderr, "UNRESOLVED p=%llu\n", (unsigned long long)n);
                        } else {
                            SurvRec rec = {n, wit.e, wtype, wit};
                            insert_top(wa->top, &wa->n_top, &rec);
                            if (sh->dump_witnesses) {
                                if (wa->n_all_wits == wa->cap_all_wits) {
                                    size_t ncap = (wa->cap_all_wits == 0) ? 1024 : wa->cap_all_wits * 2;
                                    SurvRec *nb = (SurvRec *)realloc(wa->all_wits, ncap * sizeof(SurvRec));
                                    if (!nb) { fprintf(stderr, "OOM all_wits\n"); exit(98); }
                                    wa->all_wits = nb; wa->cap_all_wits = ncap;
                                }
                                wa->all_wits[wa->n_all_wits++] = rec;
                            }
                        }
                    }
                }
            }
        }
        int done = __atomic_add_fetch(&sh->done_ri, 1, __ATOMIC_RELAXED);
        if (total_r >= 500) {
            int pct = (int)(((int64_t)done * 100) / total_r);
            int nxt = __atomic_load_n(&sh->next_pct, __ATOMIC_RELAXED);
            if (pct >= nxt && __atomic_compare_exchange_n(&sh->next_pct, &nxt, nxt + 20, 0,
                                                          __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
                double dt = now_sec() - sh->t_sieve_start;
                printf("  [progress %3d%%] done=%d/%d  elapsed=%.2fs\n", pct, done, total_r, dt);
                fflush(stdout);
            }
        }
    }

    for (int fi = 0; fi < nf; fi++) es_aligned_free(local_pats[fi]);
    free(local_pats); free(pos_q);
    es_aligned_free(bits);
    return NULL;
}

int main(int argc, char **argv) {
    init_primes();
    if (!verify_published_filters()) return 1;

    if (argc >= 10 && strcmp(argv[1], "--run") == 0) {
        uint64_t n_max   = strtoull(argv[2], NULL, 10);
        const char *wpath = argv[3];
        int n_sieve      = atoi(argv[4]);
        uint32_t q_pool  = (uint32_t)strtoul(argv[5], NULL, 10);
        uint32_t q_casc  = (uint32_t)strtoul(argv[6], NULL, 10);
        int req_start    = atoi(argv[7]);
        int req_end      = atoi(argv[8]);
        const char *json_out = argv[9];
        const char *wit_tsv  = (argc >= 11) ? argv[10] : NULL;

        double t_start = now_sec();
        uint32_t m_last = 0; int nR_total = 0, r_start = 0, r_end = 0;
        uint64_t *R_slice = NULL;
        uint64_t G = load_wheel_slice(wpath, req_start, req_end, &m_last, &nR_total, &r_start, &r_end, &R_slice);
        int n_slice = r_end - r_start;

        printf("==========================================================================\n");
        printf("STAGE 18 HARDENED: G(%u) VERIFIED FUSED-4 WORD-OR <= %llu\n", m_last, (unsigned long long)n_max);
        printf("  Slice [%d, %d) / %d (%.4f%%) | G=%llu | mean_gap=%.2f\n",
               r_start, r_end, nR_total, 100.0 * (double)n_slice / (double)nR_total,
               (unsigned long long)G, (double)G / (double)nR_total);
        printf("  n_sieve=%d (top density in q<=%u) | q_cascade=%u\n", n_sieve, q_pool, q_casc);
        printf("==========================================================================\n");
        fflush(stdout);

        /* Startup small-prime guard: all Mordell-840 primes <= q_cascade */
        int sp_ok = 0;
        for (uint64_t p = 25; p <= q_casc; p += 24) {
            if (!is_prime64(p)) continue;
            Witness wit; int wt;
            if (!solve_es_prime(p, &wit, &wt)) {
                fprintf(stderr, "SMALL PRIME FAIL p=%llu\n", (unsigned long long)p); return 1;
            }
            sp_ok++;
        }
        printf("  Startup small-prime guard PASSED: %d/%d primes <= %u\n", sp_ok, sp_ok, q_casc);

        /* Collect all primes q <= q_casc with G % q != 0 */
        PrimeFilter *pool = (PrimeFilter *)malloc(2048 * sizeof(PrimeFilter));
        PrimeFilter *gt_pool = (PrimeFilter *)malloc(2048 * sizeof(PrimeFilter));
        int n_pool = 0, n_gt_pool = 0;

        for (int pi = 0; pi < g_nprimes && g_primes_list[pi] <= q_casc; pi++) {
            uint32_t q = (uint32_t)g_primes_list[pi];
            if (q <= 3 || (G % q) == 0) continue;
            uint8_t *Sq = (uint8_t *)malloc(q);
            build_salez7_filter(q, Sq);
            int cnt = 0; for (uint32_t r = 0; r < q; r++) cnt += Sq[r];
            PrimeFilter pf = {q, (uint32_t)modinv_u64(G % q, q), Sq, NULL, (double)cnt / (double)q};
            if (q <= q_pool) pool[n_pool++] = pf;
            else gt_pool[n_gt_pool++] = pf;
        }

        /* Rank q <= q_pool by density descending */
        qsort(pool, (size_t)n_pool, sizeof(PrimeFilter), cmp_pf_desc);
        if (n_sieve > n_pool) n_sieve = n_pool;
        if (n_sieve < 0) n_sieve = 0;

        g_sieve_pf = (PrimeFilter *)malloc((size_t)(n_sieve > 0 ? n_sieve : 1) * sizeof(PrimeFilter));
        g_casc_pf  = (PrimeFilter *)malloc((size_t)(n_pool - n_sieve + n_gt_pool + 1) * sizeof(PrimeFilter));
        g_n_sieve_pf = 0; g_n_casc_pf = 0; g_max_sieve_q = 0;

        double surv_A = 1.0;
        uint32_t local_words_sum = 0;
        for (int i = 0; i < n_sieve; i++) {
            PrimeFilter pf = pool[i];
            pf.base_pat = (uint64_t *)malloc((size_t)(2 * pf.q + 2) * sizeof(uint64_t));
            build_base_pattern(pf.q, G, pf.S, pf.base_pat);
            g_sieve_pf[g_n_sieve_pf++] = pf;
            if (pf.q > g_max_sieve_q) g_max_sieve_q = pf.q;
            surv_A *= (1.0 - pf.density);
            local_words_sum += pf.q;
        }
        /* Sort Stage A ascending by q for period locality in 4-way fused OR */
        qsort(g_sieve_pf, (size_t)g_n_sieve_pf, sizeof(PrimeFilter), cmp_pf_q_asc);

        for (int i = n_sieve; i < n_pool; i++) g_casc_pf[g_n_casc_pf++] = pool[i];
        for (int i = 0; i < n_gt_pool; i++) g_casc_pf[g_n_casc_pf++] = gt_pool[i];
        qsort(g_casc_pf, (size_t)g_n_casc_pf, sizeof(PrimeFilter), cmp_pf_desc);
        free(pool); free(gt_pool);

        printf("  Filters ready: StageA=%d (max_q=%u, local_tbl=%.1f KB, est_surv=%.4e), StageB=%d\n",
               g_n_sieve_pf, g_max_sieve_q, (double)local_words_sum * 8.0 / 1024.0, surv_A, g_n_casc_pf);

        if (!verify_word_or_parity(G, R_slice, n_slice)) return 1;
        fflush(stdout);

        double t_sieve_start = now_sec();
        Shared sh; memset(&sh, 0, sizeof(sh));
        sh.n_max = n_max; sh.G = G; sh.R_slice = R_slice; sh.n_slice = n_slice;
        sh.q_cascade = q_casc; sh.dump_witnesses = (wit_tsv != NULL); sh.next_ri = 0; sh.next_pct = 20; sh.t_sieve_start = t_sieve_start;

        WorkerArg wa[NUM_THREADS]; memset(wa, 0, sizeof(wa));
        pthread_t th[NUM_THREADS];
        for (int i = 0; i < NUM_THREADS; i++) {
            wa[i].sh = &sh;
            pthread_create(&th[i], NULL, sieve_worker, &wa[i]);
        }
        for (int i = 0; i < NUM_THREADS; i++) pthread_join(th[i], NULL);

        uint64_t raw = 0, sqs = 0, ac = 0, ps = 0, unr = 0;
        double tp = 0, ts = 0, tc = 0, tsv = 0;
        SurvRec gtop[TOP_K]; int ng = 0;
        for (int i = 0; i < NUM_THREADS; i++) {
            raw += wa[i].raw_cands; sqs += wa[i].squares_skipped;
            ac += wa[i].after_casc; ps += wa[i].primes_solved; unr += wa[i].unresolved;
            tp += wa[i].t_prep; ts += wa[i].t_sieve; tc += wa[i].t_casc; tsv += wa[i].t_solve;
            for (int j = 0; j < wa[i].n_top; j++) insert_top(gtop, &ng, &wa[i].top[j]);
        }
        double dt = now_sec() - t_sieve_start;
        double shard_frac = (double)n_slice / (double)nR_total;
        double eff_n = (double)n_max * shard_frac;
        double rate = eff_n / (dt > 1e-9 ? dt : 1e-9);
        double dt_sum = tp + ts + tc + tsv; if (dt_sum < 1e-9) dt_sum = 1.0;

        double eta_1e18_min = (1e18 / rate) / 60.0;
        double eta_1e19_h   = (1e19 / rate) / 3600.0;

        printf("  Wall time (shard %.4f%%) : %.3f s  (eff rate = %.3e ints/s)\n",
               100.0 * shard_frac, dt, rate);
        printf("  Full-scale ETAs          : 10^18=%.2fmin | 10^19=%.2fh (%.2fd)\n",
               eta_1e18_min, eta_1e19_h, eta_1e19_h / 24.0);
        printf("  Counts                   : raw=%llu  sq=%llu  after_casc=%llu  primes=%llu  unresolved=%llu\n",
               (unsigned long long)raw, (unsigned long long)sqs, (unsigned long long)ac,
               (unsigned long long)ps, (unsigned long long)unr);
        printf("  Thread-time breakdown    : prep=%.1f%% | word-OR=%.1f%% | cascade=%.1f%% | MR+solve=%.1f%%\n",
               100.0 * tp / dt_sum, 100.0 * ts / dt_sum, 100.0 * tc / dt_sum, 100.0 * tsv / dt_sum);

        FILE *fp = fopen(json_out, "w");
        if (fp) {
            fprintf(fp, "{\n");
            fprintf(fp, "  \"n_max\": %llu,\n  \"m_last\": %u,\n  \"G\": %llu,\n  \"n_R\": %d,\n",
                    (unsigned long long)n_max, m_last, (unsigned long long)G, nR_total);
            fprintf(fp, "  \"r_start\": %d,\n  \"r_end\": %d,\n  \"shard_frac\": %.8f,\n",
                    r_start, r_end, shard_frac);
            fprintf(fp, "  \"n_sieve\": %d,\n  \"q_pool\": %u,\n  \"q_cascade\": %u,\n",
                    g_n_sieve_pf, q_pool, q_casc);
            fprintf(fp, "  \"stage_a_max_q\": %u,\n  \"stage_a_local_kb\": %.2f,\n  \"stage_a_est_surv\": %.6e,\n",
                    g_max_sieve_q, (double)local_words_sum * 8.0 / 1024.0, surv_A);
            fprintf(fp, "  \"raw_cands\": %llu,\n  \"squares_skipped\": %llu,\n  \"after_cascade\": %llu,\n  \"primes_solved\": %llu,\n  \"unresolved\": %llu,\n",
                    (unsigned long long)raw, (unsigned long long)sqs, (unsigned long long)ac,
                    (unsigned long long)ps, (unsigned long long)unr);
            fprintf(fp, "  \"precompute_s\": %.4f,\n  \"wall_s\": %.4f,\n  \"ints_per_s\": %.2f,\n",
                    t_sieve_start - t_start, dt, rate);
            fprintf(fp, "  \"eta_1e18_min\": %.2f,\n  \"eta_1e19_h\": %.3f,\n",
                    eta_1e18_min, eta_1e19_h);
            fprintf(fp, "  \"pct_prep\": %.2f,\n  \"pct_sieve\": %.2f,\n  \"pct_cascade\": %.2f,\n  \"pct_solve\": %.2f,\n",
                    100.0 * tp / dt_sum, 100.0 * ts / dt_sum, 100.0 * tc / dt_sum, 100.0 * tsv / dt_sum);
            fprintf(fp, "  \"top_survivors\": [\n");
            for (int i = 0; i < ng; i++) {
                fprintf(fp, "    {\"p\": %llu, \"min_e\": %d, \"type\": \"%s\", \"a\": %llu, \"b\": %llu, \"c\": %llu, \"d\": %llu}%s\n",
                        (unsigned long long)gtop[i].p, gtop[i].min_e, gtop[i].type == 1 ? "I" : "II",
                        (unsigned long long)gtop[i].w.a, (unsigned long long)gtop[i].w.b,
                        (unsigned long long)gtop[i].w.c, (unsigned long long)gtop[i].w.d,
                        (i + 1 < ng) ? "," : "");
            }
            fprintf(fp, "  ]\n}\n");
            fclose(fp);
        }
        if (wit_tsv != NULL) {
            FILE *wf = fopen(wit_tsv, "w");
            if (!wf) { fprintf(stderr, "Cannot open witness TSV %s\n", wit_tsv); return 1; }
            fprintf(wf, "p\te\ttype\ta\tb\tc\td\n");
            size_t tot_w = 0;
            for (int i = 0; i < NUM_THREADS; i++) {
                for (size_t j = 0; j < wa[i].n_all_wits; j++) {
                    const SurvRec *r = &wa[i].all_wits[j];
                    fprintf(wf, "%llu\t%d\t%s\t%llu\t%llu\t%llu\t%llu\n",
                            (unsigned long long)r->p, r->min_e, (r->type == 1) ? "I" : "II",
                            (unsigned long long)r->w.a, (unsigned long long)r->w.b,
                            (unsigned long long)r->w.c, (unsigned long long)r->w.d);
                    tot_w++;
                }
                free(wa[i].all_wits);
            }
            fclose(wf);
            printf("  Dumped %zu runtime-verified witnesses -> %s\n", tot_w, wit_tsv);
        }
        for (int i = 0; i < g_n_sieve_pf; i++) { free(g_sieve_pf[i].S); free(g_sieve_pf[i].base_pat); }
        for (int i = 0; i < g_n_casc_pf; i++) free(g_casc_pf[i].S);
        free(R_slice); free(g_sieve_pf); free(g_casc_pf);
        return (unr == 0) ? 0 : 1;
    }

    fprintf(stderr, "Invalid args. Use --run <N_max> <wheel> <n_sieve> <q_pool> <q_cascade> <r0> <r1> <json_out>\n");
    return 1;
}
