/* Stage 14: 10^18-Ready Complete Salez-7 + G_8 CRT Wheel + Universal Word-OR AVX2 C Engine.
 *
 * Key upgrades over Stage 13A:
 *   1. Universal Word-OR AVX2 Sieve: for each Stage A prime q, precomputes a 2-period
 *      bit-pattern base_q[2*q+2]; per residue r0, shifts into local_q[q] and ORs ALL
 *      |S_q| banned residues in ONE contiguous AVX2-vectorizable word loop (no scalar
 *      bit-setting!). Verified bit-for-bit against direct modulo evaluation at startup.
 *   2. G_8(29) = 25,878,772,920 and G_8(31) = 27,663,515,880 binary-cached CRT wheels
 *      (build once, load in < 20 ms) using O(log^2 F) Tonelli-Shanks + Hensel + CRT.
 *   3. True 10^18-safe arithmetic (__uint128_t guarded Type I + uint64_t Type II),
 *      fast is_square64() reject, and startup exact verification of all primes <= q_cascade
 *      (eliminating all n == q branches from hot loops!).
 *   4. Resumable residue-range sharding: [r_start, r_end) + JSON checkpoint output.
 *
 * Usage:
 *   stage14_g8_1e18_engine.exe --build-wheel <29|31> <wheel_file> [max_kill_d]
 *   stage14_g8_1e18_engine.exe --run <N_max> <wheel_file> <q_sieve> <q_cascade> <r_start> <r_end> <json_out>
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
    /* Quadratic residues mod 64 bitmask */
    static const uint64_t m64 = 0x0202021202030213ULL;
    if (!((m64 >> (n & 63ULL)) & 1ULL)) return 0;
    uint64_t s = (uint64_t)sqrtl((long double)n);
    while ((s + 1ULL) * (s + 1ULL) <= n) s++;
    while (s * s > n) s--;
    return (s * s == n);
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

/* ---------- Salez-7 Filter Generator (byte array OR sparse callback) ---------- */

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

/* ---------- Witness Solver (10^18-safe Type II + guarded Type I) ---------- */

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

static int solve_es_prime(uint64_t p, Witness *wit, int *wtype) {
    for (int e = 3; e <= E_MAX; e += 4) {
        uint64_t Ke = (p + (uint64_t)e) / 4ULL;
        if (find_pair_mod_e(Ke, e, wit)) { *wtype = 2; return 1; }
        __uint128_t Me128 = ((__uint128_t)p * (uint64_t)e + 1ULL) / 4ULL;
        if (Me128 <= ( __uint128_t)UINT64_MAX) {
            if (find_pair_mod_e((uint64_t)Me128, e, wit)) { *wtype = 1; return 1; }
        }
    }
    return 0;
}

/* ---------- Wheel Builder + Binary Disk Cache ---------- */

static void build_and_save_wheel(uint32_t m8, const char *path, uint32_t max_kill_d) {
    double t0 = now_sec();
    uint32_t wp[8] = {5, 7, 11, 13, 17, 19, 23, m8};
    uint64_t G = 24ULL;
    uint64_t *R = (uint64_t *)malloc(sizeof(uint64_t));
    R[0] = 1; int nR = 1;

    uint8_t *pf[8];
    for (int i = 0; i < 8; i++) {
        pf[i] = (uint8_t *)malloc(wp[i]);
        build_salez7_filter(wp[i], pf[i]);
    }

    for (int li = 0; li < 8; li++) {
        uint32_t m = wp[li];
        uint64_t newG = G * m;
        int ncap = nR * (int)m;
        uint64_t *R2 = (uint64_t *)malloc((size_t)ncap * sizeof(uint64_t));
        if (!R2) { fprintf(stderr, "OOM R2 li=%d ncap=%d\n", li, ncap); exit(1); }
        int nR2 = 0;
        for (int i = 0; i < nR; i++) {
            for (uint32_t a = 0; a < m; a++) {
                if (pf[li][a]) continue;
                R2[nR2++] = chrem2(R[i], G, a, m);
            }
        }
        free(R);

        uint64_t prod = newG / 24ULL;
        uint64_t divs[512];
        int nd = get_divisors(prod, divs);
        uint8_t *alive = (uint8_t *)malloc((size_t)nR2);
        memset(alive, 1, (size_t)nR2);
        int killed_small = 0, killed_big = 0;

        for (int di = 0; di < nd; di++) {
            uint64_t d64 = divs[di];
            if (d64 <= m || d64 % m != 0) continue;
            if (li == 7 && d64 > max_kill_d) continue;
            uint32_t d = (uint32_t)d64;
            uint8_t *Sd = (uint8_t *)malloc((size_t)d);
            if (!Sd) { fprintf(stderr, "OOM Sd d=%u\n", d); exit(1); }
            build_salez7_filter(d, Sd);
            for (int j = 0; j < nR2; j++) {
                if (alive[j] && Sd[R2[j] % d]) {
                    alive[j] = 0;
                    if (d <= 500000U) killed_small++; else killed_big++;
                }
            }
            free(Sd);
        }

        R = (uint64_t *)malloc((size_t)nR2 * sizeof(uint64_t));
        nR = 0;
        for (int j = 0; j < nR2; j++) if (alive[j]) R[nR++] = R2[j];
        free(R2); free(alive);
        G = newG;
        printf("  Wheel L%d (m=%2u): G=%12llu  |R|=%7d  gap=%8.2f  (killed_small=%d, killed_big=%d)\n",
               li + 1, m, (unsigned long long)G, nR, (double)G / nR, killed_small, killed_big);
        fflush(stdout);
        if (li == 6 && nR != 147348) { fprintf(stderr, "FATAL: |R_7|=%d != 147348\n", nR); exit(1); }
    }
    for (int i = 0; i < 8; i++) free(pf[i]);

    /* Sort R ascending for clean sharding / cache locality */
    qsort(R, (size_t)nR, sizeof(uint64_t), cmp_u64);

    FILE *fp = fopen(path, "wb");
    if (!fp) { fprintf(stderr, "Cannot write %s\n", path); exit(1); }
    uint64_t magic = WHEEL_MAGIC;
    uint32_t unR = (uint32_t)nR;
    fwrite(&magic, sizeof(uint64_t), 1, fp);
    fwrite(&G, sizeof(uint64_t), 1, fp);
    fwrite(&m8, sizeof(uint32_t), 1, fp);
    fwrite(&unR, sizeof(uint32_t), 1, fp);
    fwrite(R, sizeof(uint64_t), (size_t)nR, fp);
    fclose(fp);
    printf("  Saved %s (|R_8(%u)|=%d, G=%llu, mean_gap=%.2f) in %.2f s\n",
           path, m8, nR, (unsigned long long)G, (double)G / nR, now_sec() - t0);
    free(R);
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
    if (fread(R, sizeof(uint64_t), (size_t)nR, fp) != (size_t)nR) { fprintf(stderr, "Truncated R\n"); exit(1); }
    fclose(fp);
    *out_m8 = m8; *out_R = R; *out_nR = (int)nR;
    return G;
}

/* ---------- Universal Word-OR Sieve Filter Structures ---------- */

typedef struct {
    uint32_t q;
    uint32_t invG;
    uint8_t *S;
    uint64_t *base_pat;  /* length 2*q + 2 words (universal bit-pattern) */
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

static inline void build_local_pattern(uint32_t q, uint32_t invG, const uint64_t *base_q, uint64_t r0, uint64_t *local_q) {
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

static int verify_word_or_parity(uint64_t G, const uint64_t *R, int nR) {
    uint64_t *bits = (uint64_t *)es_aligned_malloc(CHUNK_WORDS * sizeof(uint64_t), 64);
    uint64_t *ref  = (uint64_t *)es_aligned_malloc(CHUNK_WORDS * sizeof(uint64_t), 64);
    uint64_t *local = (uint64_t *)malloc((size_t)(g_max_sieve_q + 4) * sizeof(uint64_t));
    int step = (nR > 50) ? (nR / 50) : 1;
    int checked = 0;
    for (int ri = 0; ri < nR && checked < 50; ri += step, checked++) {
        uint64_t r0 = R[ri];
        memset(bits, 0, CHUNK_WORDS * sizeof(uint64_t));
        memset(ref,  0, CHUNK_WORDS * sizeof(uint64_t));
        for (int fi = 0; fi < g_n_sieve_pf; fi++) {
            uint32_t q = g_sieve_pf[fi].q;
            build_local_pattern(q, g_sieve_pf[fi].invG, g_sieve_pf[fi].base_pat, r0, local);
            uint64_t w = 0;
            while (w < CHUNK_WORDS) {
                uint64_t take = q;
                if (take > CHUNK_WORDS - w) take = CHUNK_WORDS - w;
                for (uint64_t t = 0; t < take; t++) bits[w + t] |= local[t];
                w += take;
            }
            const uint8_t *S = g_sieve_pf[fi].S;
            for (uint64_t k = 0; k < CHUNK_K; k++) {
                if (S[(r0 + k * G) % q]) ref[k >> 6] |= (1ULL << (k & 63));
            }
        }
        if (memcmp(bits, ref, CHUNK_WORDS * sizeof(uint64_t)) != 0) {
            fprintf(stderr, "WORD-OR PARITY FAIL at ri=%d r0=%llu!\n", ri, (unsigned long long)r0);
            return 0;
        }
    }
    es_aligned_free(bits); es_aligned_free(ref); free(local);
    printf("  Universal Word-OR AVX2 parity self-test: %d/%d residues BIT-FOR-BIT EXACT!\n", checked, checked);
    return 1;
}

static inline void apply_pat_copy(uint64_t *dst, const uint64_t *pat, uint32_t q, uint32_t pos, uint64_t n_words) {
    uint64_t w = 0; uint32_t p = pos;
    while (w < n_words) {
        uint64_t take = (uint64_t)(q - p);
        if (take > n_words - w) take = n_words - w;
        memcpy(dst + w, pat + p, (size_t)take * sizeof(uint64_t));
        w += take; p = 0;
    }
}

static inline void apply_pat_or(uint64_t *dst, const uint64_t *pat, uint32_t q, uint32_t pos, uint64_t n_words) {
    uint64_t w = 0; uint32_t p = pos;
    while (w < n_words) {
        uint64_t take = (uint64_t)(q - p);
        if (take > n_words - w) take = n_words - w;
        uint64_t *dptr = dst + w;
        const uint64_t *sptr = pat + p;
        for (uint64_t t = 0; t < take; t++) dptr[t] |= sptr[t];
        w += take; p = 0;
    }
}

/* ---------- Multithreaded Worker ---------- */

typedef struct { uint64_t p; int min_e; int type; Witness w; } SurvRec;

typedef struct {
    uint64_t n_max, G;
    uint64_t *R;
    int r_start, r_end;
    uint64_t q_cascade;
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
    double t_sieve, t_casc, t_solve;
    SurvRec top[TOP_K];
    int n_top;
} WorkerArg;

static void *sieve_worker(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    Shared *sh = wa->sh;
    uint64_t G = sh->G, n_max = sh->n_max, q_casc = sh->q_cascade;
    int nf = g_n_sieve_pf;
    int total_r = sh->r_end - sh->r_start;

    uint64_t *bits = (uint64_t *)es_aligned_malloc(CHUNK_WORDS * sizeof(uint64_t), 64);
    uint64_t **local_pats = (uint64_t **)malloc((size_t)nf * sizeof(uint64_t *));
    uint32_t *pos_q = (uint32_t *)malloc((size_t)nf * sizeof(uint32_t));
    uint32_t *step_q = (uint32_t *)malloc((size_t)nf * sizeof(uint32_t));
    for (int fi = 0; fi < nf; fi++) {
        uint32_t q = g_sieve_pf[fi].q;
        local_pats[fi] = (uint64_t *)es_aligned_malloc(((size_t)q + 4) * sizeof(uint64_t), 64);
        step_q[fi] = (uint32_t)(CHUNK_WORDS % q);
    }

    for (;;) {
        int ri = __atomic_fetch_add(&sh->next_ri, 1, __ATOMIC_RELAXED);
        if (ri >= sh->r_end) break;
        uint64_t r0 = sh->R[ri];
        if (r0 <= n_max) {
            uint64_t total_k = (n_max - r0) / G + 1ULL;
            for (int fi = 0; fi < nf; fi++) {
                build_local_pattern(g_sieve_pf[fi].q, g_sieve_pf[fi].invG,
                                    g_sieve_pf[fi].base_pat, r0, local_pats[fi]);
                pos_q[fi] = 0;
            }

            for (uint64_t k0 = 0; k0 < total_k; k0 += CHUNK_K) {
                uint64_t k_len = (k0 + CHUNK_K <= total_k) ? CHUNK_K : (total_k - k0);
                uint64_t n_words = (k_len + 63ULL) >> 6;
                double t0 = now_sec();
                if (nf > 0) {
                    apply_pat_copy(bits, local_pats[0], g_sieve_pf[0].q, pos_q[0], n_words);
                    pos_q[0] = (pos_q[0] + step_q[0]) % g_sieve_pf[0].q;
                    for (int fi = 1; fi < nf; fi++) {
                        uint32_t q = g_sieve_pf[fi].q;
                        apply_pat_or(bits, local_pats[fi], q, pos_q[fi], n_words);
                        pos_q[fi] = (pos_q[fi] + step_q[fi]) % q;
                    }
                } else {
                    memset(bits, 0, (size_t)n_words * sizeof(uint64_t));
                }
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
                        /* Check top 16 high-density cascade filters first, then square test */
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
                double frac = (double)done / (double)total_r;
                double eff_n = (double)n_max * ((double)total_r / (double)(sh->r_end > 0 ? sh->r_end : 1)) * frac;
                (void)eff_n;
                printf("  [progress %3d%%] done=%d/%d  elapsed=%.2fs\n", pct, done, total_r, dt);
                fflush(stdout);
            }
        }
    }

    for (int fi = 0; fi < nf; fi++) es_aligned_free(local_pats[fi]);
    free(local_pats); free(pos_q); free(step_q);
    es_aligned_free(bits);
    return NULL;
}

int main(int argc, char **argv) {
    init_primes();
    if (!verify_published_filters()) return 1;

    if (argc >= 4 && strcmp(argv[1], "--build-wheel") == 0) {
        uint32_t m8 = (uint32_t)strtoul(argv[2], NULL, 10);
        const char *wpath = argv[3];
        uint32_t max_kill_d = (argc >= 5) ? (uint32_t)strtoul(argv[4], NULL, 10) : 5000000U;
        if (m8 != 29 && m8 != 31) { fprintf(stderr, "m8 must be 29 or 31\n"); return 1; }
        printf("==========================================================================\n");
        printf("STAGE 14: BUILDING G_8(%u) WHEEL -> %s (max_kill_d=%u)\n", m8, wpath, max_kill_d);
        printf("==========================================================================\n");
        build_and_save_wheel(m8, wpath, max_kill_d);
        return 0;
    }

    if (argc >= 9 && strcmp(argv[1], "--run") == 0) {
        uint64_t n_max = strtoull(argv[2], NULL, 10);
        const char *wpath = argv[3];
        uint32_t q_sieve = (uint32_t)strtoul(argv[4], NULL, 10);
        uint32_t q_casc  = (uint32_t)strtoul(argv[5], NULL, 10);
        int r_start = atoi(argv[6]);
        int r_end   = atoi(argv[7]);
        const char *json_out = argv[8];

        double t_start = now_sec();
        uint32_t m8 = 0; uint64_t *R = NULL; int nR = 0;
        uint64_t G = load_wheel(wpath, &m8, &R, &nR);
        if (r_end <= 0 || r_end > nR) r_end = nR;
        if (r_start < 0 || r_start >= r_end) { fprintf(stderr, "Bad range [%d,%d)\n", r_start, r_end); return 1; }

        printf("==========================================================================\n");
        printf("STAGE 14: G_8(%u) WORD-OR AVX2 SIEVE <= %llu  [%d, %d) / %d\n",
               m8, (unsigned long long)n_max, r_start, r_end, nR);
        printf("  G=%llu  mean_gap=%.2f  q_sieve=%u  q_cascade=%u\n",
               (unsigned long long)G, (double)G / nR, q_sieve, q_casc);
        printf("==========================================================================\n");
        fflush(stdout);

        /* Verify ALL primes <= q_casc directly at startup (eliminates n == q checks!) */
        int sp_ok = 0;
        for (uint64_t p = 25; p <= q_casc; p += 24) {
            if (!is_prime64(p)) continue;
            Witness wit; int wt;
            if (!solve_es_prime(p, &wit, &wt)) { fprintf(stderr, "SMALL PRIME FAIL p=%llu\n", (unsigned long long)p); return 1; }
            sp_ok++;
        }
        printf("  Startup small-prime guard PASSED: %d/%d primes <= %u\n", sp_ok, sp_ok, q_casc);

        /* Build Stage A (word-OR) and Stage B (cascade) prime filters */
        g_sieve_pf = (PrimeFilter *)malloc(2048 * sizeof(PrimeFilter));
        g_casc_pf  = (PrimeFilter *)malloc(2048 * sizeof(PrimeFilter));
        g_n_sieve_pf = 0; g_n_casc_pf = 0; g_max_sieve_q = 0;

        for (int pi = 0; pi < g_nprimes && g_primes_list[pi] <= q_casc; pi++) {
            uint32_t q = (uint32_t)g_primes_list[pi];
            if (q <= 23 || q == m8) continue;
            uint8_t *Sq = (uint8_t *)malloc(q);
            build_salez7_filter(q, Sq);
            int cnt = 0; for (uint32_t r = 0; r < q; r++) cnt += Sq[r];
            PrimeFilter pf;
            pf.q = q;
            pf.invG = (uint32_t)modinv_u64(G % q, q);
            pf.S = Sq;
            pf.density = (double)cnt / (double)q;
            if (q <= q_sieve) {
                pf.base_pat = (uint64_t *)malloc((size_t)(2 * q + 2) * sizeof(uint64_t));
                build_base_pattern(q, G, Sq, pf.base_pat);
                g_sieve_pf[g_n_sieve_pf++] = pf;
                if (q > g_max_sieve_q) g_max_sieve_q = q;
            } else {
                pf.base_pat = NULL;
                g_casc_pf[g_n_casc_pf++] = pf;
            }
        }
        qsort(g_sieve_pf, (size_t)g_n_sieve_pf, sizeof(PrimeFilter), cmp_pf_desc);
        qsort(g_casc_pf,  (size_t)g_n_casc_pf,  sizeof(PrimeFilter), cmp_pf_desc);
        printf("  Filters ready: word-OR=%d (q<=%u), cascade=%d (%u<q<=%u)\n",
               g_n_sieve_pf, q_sieve, g_n_casc_pf, q_sieve, q_casc);

        if (!verify_word_or_parity(G, R, nR)) return 1;
        fflush(stdout);

        double t_sieve_start = now_sec();
        Shared sh; memset(&sh, 0, sizeof(sh));
        sh.n_max = n_max; sh.G = G; sh.R = R; sh.r_start = r_start; sh.r_end = r_end;
        sh.q_cascade = q_casc; sh.next_ri = r_start; sh.next_pct = 20; sh.t_sieve_start = t_sieve_start;

        WorkerArg wa[NUM_THREADS]; memset(wa, 0, sizeof(wa));
        pthread_t th[NUM_THREADS];
        for (int i = 0; i < NUM_THREADS; i++) {
            wa[i].sh = &sh;
            pthread_create(&th[i], NULL, sieve_worker, &wa[i]);
        }
        for (int i = 0; i < NUM_THREADS; i++) pthread_join(th[i], NULL);

        uint64_t raw = 0, sqs = 0, ac = 0, ps = 0, unr = 0;
        double ts = 0, tc = 0, tsv = 0;
        SurvRec gtop[TOP_K]; int ng = 0;
        for (int i = 0; i < NUM_THREADS; i++) {
            raw += wa[i].raw_cands; sqs += wa[i].squares_skipped;
            ac += wa[i].after_casc; ps += wa[i].primes_solved; unr += wa[i].unresolved;
            ts += wa[i].t_sieve; tc += wa[i].t_casc; tsv += wa[i].t_solve;
            for (int j = 0; j < wa[i].n_top; j++) insert_top(gtop, &ng, &wa[i].top[j]);
        }
        double dt = now_sec() - t_sieve_start;
        double shard_frac = (double)(r_end - r_start) / (double)nR;
        double eff_n = (double)n_max * shard_frac;
        double rate = eff_n / (dt > 1e-9 ? dt : 1e-9);
        double dt_sum = ts + tc + tsv; if (dt_sum < 1e-9) dt_sum = 1.0;

        printf("  Wall time (shard %.2f%%) : %.3f s  (eff rate = %.2e ints/s)\n", 100.0 * shard_frac, dt, rate);
        printf("  Full-scale ETAs        : 10^15=%.1fs | 10^16=%.2fmin | 10^17=%.2fh | 10^18=%.2fh (%.2fd)\n",
               1e15 / rate, 1e16 / rate / 60.0, 1e17 / rate / 3600.0, 1e18 / rate / 3600.0, 1e18 / rate / 86400.0);
        printf("  Counts                 : raw=%llu  sq=%llu  after_casc=%llu  primes=%llu  unresolved=%llu\n",
               (unsigned long long)raw, (unsigned long long)sqs, (unsigned long long)ac,
               (unsigned long long)ps, (unsigned long long)unr);
        printf("  Thread-time breakdown  : word-OR=%.1f%% | cascade=%.1f%% | MR+solve=%.1f%%\n",
               100.0 * ts / dt_sum, 100.0 * tc / dt_sum, 100.0 * tsv / dt_sum);

        FILE *fp = fopen(json_out, "w");
        if (fp) {
            fprintf(fp, "{\n");
            fprintf(fp, "  \"n_max\": %llu,\n  \"m8\": %u,\n  \"G\": %llu,\n  \"n_R\": %d,\n",
                    (unsigned long long)n_max, m8, (unsigned long long)G, nR);
            fprintf(fp, "  \"r_start\": %d,\n  \"r_end\": %d,\n  \"shard_frac\": %.8f,\n",
                    r_start, r_end, shard_frac);
            fprintf(fp, "  \"q_sieve\": %u,\n  \"q_cascade\": %u,\n", q_sieve, q_casc);
            fprintf(fp, "  \"raw_cands\": %llu,\n  \"squares_skipped\": %llu,\n  \"after_cascade\": %llu,\n  \"primes_solved\": %llu,\n  \"unresolved\": %llu,\n",
                    (unsigned long long)raw, (unsigned long long)sqs, (unsigned long long)ac,
                    (unsigned long long)ps, (unsigned long long)unr);
            fprintf(fp, "  \"precompute_s\": %.4f,\n  \"wall_s\": %.4f,\n  \"ints_per_s\": %.2f,\n",
                    t_sieve_start - t_start, dt, rate);
            fprintf(fp, "  \"eta_1e16_min\": %.2f,\n  \"eta_1e17_h\": %.2f,\n  \"eta_1e18_h\": %.2f,\n",
                    1e16 / rate / 60.0, 1e17 / rate / 3600.0, 1e18 / rate / 3600.0);
            fprintf(fp, "  \"pct_sieve\": %.2f,\n  \"pct_cascade\": %.2f,\n  \"pct_solve\": %.2f,\n",
                    100.0 * ts / dt_sum, 100.0 * tc / dt_sum, 100.0 * tsv / dt_sum);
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
        free(R); free(g_sieve_pf); free(g_casc_pf);
        return (unr == 0) ? 0 : 1;
    }

    fprintf(stderr, "Invalid args. Use --build-wheel or --run.\n");
    return 1;
}
