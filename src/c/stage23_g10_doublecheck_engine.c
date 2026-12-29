/* Stage 23: Heterogeneous Second-Wheel G_10(m9, m10) Double-Check 10^20 Engine.
 *
 * Upgraded from Stage 21 with:
 *   1. Parameterized m10 and first_n CLI flags (e.g., wheel_G9_47.bin lifted by m10 = 71
 *      giving G_10(47, 71) = 86,357,465,234,040, orthogonal to Stage 21's G_10(31, 47)).
 *   2. Division-free Stage B cascade acceleration:
 *      - Precomputed 64-bit Barrett multiplier mu = floor(2^64 / q) and g_mod = G mod q.
 *      - mod128_barrett() eliminates integer division across the full cascade.
 *      - Hot pre-square loop (ci < first_n) computes (r0_mod + k * g_mod) mod q via fast_mod
 *        whenever k <= 10^12 (always true for 10^20 with G_10(47, 71): k <= 1,157,977).
 *
 * CLI modes:
 *   --lift-stats <wheel_G9.bin> <m10> <base_start> <base_end> <max_kill_d> <json_out>
 *   --run <N_max_u128> <wheel_G9.bin> <m10> <max_kill_d> <n_sieve> <first_n> <q_pool>
 *         <q_cascade> <base_start> <base_end> <json_out> <tsv_out>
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

#define WHEEL_MAGIC 0x4553573847380001ULL
#define DEFAULT_THREADS 16
#define MAX_THREADS 64
static int g_num_threads = DEFAULT_THREADS;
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
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* ---------- Exact 128-Bit Formatting & Arithmetic ---------- */

static u128 parse_u128(const char *s) {
    u128 v = 0;
    while (*s == ' ' || *s == '\t') s++;
    while (*s >= '0' && *s <= '9') {
        v = v * (u128)10 + (u128)(*s - '0');
        s++;
    }
    return v;
}

static char *u128_to_str(u128 v, char *buf) {
    char tmp[64];
    int i = 0;
    if (v == 0) { buf[0] = '0'; buf[1] = '\0'; return buf; }
    while (v > 0) {
        tmp[i++] = (char)('0' + (int)(v % 10));
        v /= 10;
    }
    int j = 0;
    while (i > 0) buf[j++] = tmp[--i];
    buf[j] = '\0';
    return buf;
}

static inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * b) % m);
}

static uint64_t powmod64(uint64_t b, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    b %= m;
    while (e) {
        if (e & 1) r = mulmod64(r, b, m);
        b = mulmod64(b, b, m);
        e >>= 1;
    }
    return r;
}

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static int64_t gcdex(int64_t a, int64_t b, int64_t *x, int64_t *y) {
    if (b == 0) { *x = 1; *y = 0; return a; }
    int64_t x1 = 0, y1 = 0;
    int64_t g = gcdex(b, a % b, &x1, &y1);
    *x = y1;
    *y = x1 - (a / b) * y1;
    return g;
}

static uint64_t modinv_u64(uint64_t a, uint64_t m) {
    if (m <= 1) return 0;
    int64_t x = 0, y = 0;
    int64_t g = gcdex((int64_t)(a % m), (int64_t)m, &x, &y);
    if (g != 1) return 0;
    x %= (int64_t)m;
    if (x < 0) x += (int64_t)m;
    return (uint64_t)x;
}

static uint64_t chrem2(uint64_t r0, uint64_t m0, uint64_t r1, uint64_t m1) {
    uint64_t inv = modinv_u64(m0 % m1, m1);
    uint64_t diff = (r1 % m1 + m1 - r0 % m1) % m1;
    uint64_t k = (uint64_t)(((u128)diff * inv) % m1);
    return (r0 % m0) + k * m0;
}

static inline uint64_t barrett_mu(uint64_t d) {
    return (uint64_t)((((u128)1) << 64) / d);
}

static inline uint64_t fast_mod(uint64_t x, uint64_t d, uint64_t mu) {
    uint64_t q = (uint64_t)(((u128)x * mu) >> 64);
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
        uint64_t x = (i == 0) ? UINT64_MAX : (i == 1) ? 37705372144439ULL : s;
        uint64_t mu = barrett_mu(d);
        if (fast_mod(x, d, mu) != (x % d)) {
            fprintf(stderr, "BARRETT FAIL i=%d\n", i);
            return 0;
        }
    }
    return 1;
}

static inline u128 addmod128(u128 a, u128 b, u128 m) {
    a %= m; b %= m;
    return (a >= m - b) ? (a - (m - b)) : (a + b);
}

static inline u128 mulmod128(u128 a, u128 b, u128 m) {
    a %= m; b %= m;
    if (a == 0 || b == 0) return 0;
    if (m <= (u128)UINT64_MAX) return (u128)(((u128)(uint64_t)a * (uint64_t)b) % m);
    if (m < ((u128)1 << 68)) {
        const u128 mask58 = (((u128)1) << 58) - 1;
        u128 a_lo = a & mask58;
        u128 a_hi = a >> 58;
        u128 t1 = (a_hi * b) % m;
        t1 = (t1 << 58) % m;
        u128 t2 = (a_lo * b) % m;
        return addmod128(t1, t2, m);
    }
    /* Overflow-free Russian-peasant fallback for arbitrary 128-bit m */
    u128 res = 0;
    while (b > 0) {
        if (b & 1) res = addmod128(res, a, m);
        a = addmod128(a, a, m);
        b >>= 1;
    }
    return res;
}

static u128 powmod128(u128 b, u128 e, u128 m) {
    u128 r = 1;
    b %= m;
    while (e > 0) {
        if (e & 1) r = mulmod128(r, b, m);
        b = mulmod128(b, b, m);
        e >>= 1;
    }
    return r;
}

static u128 gcd128(u128 a, u128 b) {
    while (b > 0) { u128 t = a % b; a = b; b = t; }
    return a;
}

static inline int is_square128(u128 n) {
    static const uint64_t m64 = 0x0202021202030213ULL;
    if (!((m64 >> ((uint64_t)n & 63ULL)) & 1ULL)) return 0;
    if (n <= 1) return 1;
    u128 s = (u128)sqrtl((long double)n);
    if (s == 0) s = 1;
    /* Newton refinement guarded against overflow */
    for (int it = 0; it < 6; it++) {
        u128 ns = (s + n / s) >> 1;
        if (ns == s) break;
        s = ns;
    }
    while (s > 0 && s > n / s) s--;
    while ((s + 1) <= n / (s + 1)) s++;
    return (s <= n / s) && (s * s == n);
}

static int is_prime128(u128 n) {
    if (n < 2) return 0;
    static const uint64_t bs[12] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == (u128)bs[i]) return 1;
        if ((n % bs[i]) == 0) return 0;
    }
    u128 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        u128 a = bs[i];
        if (a >= n) break;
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

static u128 pollard_brent128(u128 n, uint64_t c_seed) {
    if ((n & 1) == 0) return 2;
    u128 c = (u128)c_seed % (n - 1);
    if (c == 0) c = 1;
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
            g = gcd128(q, n);
            k += lim;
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

typedef struct { uint64_t p; int e; } Fac64;
typedef struct { u128 p; int e; } Fac128;

static void factor_rec64(uint64_t n, uint64_t *raw, int *cnt) {
    if (n <= 1) return;
    if (is_prime128((u128)n)) { raw[(*cnt)++] = n; return; }
    uint64_t d = n;
    for (uint64_t c = 1; d == n; c++) d = (uint64_t)pollard_brent128((u128)n, c);
    factor_rec64(d, raw, cnt);
    factor_rec64(n / d, raw, cnt);
}

static void factor_rec128(u128 n, u128 *raw, int *cnt) {
    if (n <= 1) return;
    if (is_prime128(n)) { raw[(*cnt)++] = n; return; }
    u128 d = n;
    for (uint64_t c = 1; d == n; c++) d = pollard_brent128(n, c);
    factor_rec128(d, raw, cnt);
    factor_rec128(n / d, raw, cnt);
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static int cmp_u128(const void *a, const void *b) {
    u128 x = *(const u128 *)a, y = *(const u128 *)b;
    return (x > y) - (x < y);
}

static int factor64(uint64_t n, Fac64 *facs) {
    uint64_t raw[64];
    int rcnt = 0;
    for (int i = 0; i < g_nprimes && g_primes_list[i] <= 1000; i++) {
        uint64_t sp = g_primes_list[i];
        if (sp * sp > n) break;
        while (n % sp == 0) { raw[rcnt++] = sp; n /= sp; }
    }
    if (n > 1) {
        if (n < 1000000ULL) raw[rcnt++] = n;
        else factor_rec64(n, raw, &rcnt);
    }
    if (rcnt == 0) return 0;
    qsort(raw, (size_t)rcnt, sizeof(uint64_t), cmp_u64);
    int nf = 0;
    for (int i = 0; i < rcnt; i++) {
        if (nf > 0 && facs[nf - 1].p == raw[i]) facs[nf - 1].e++;
        else facs[nf++] = (Fac64){raw[i], 1};
    }
    return nf;
}

static int factor128(u128 n, Fac128 *facs) {
    u128 raw[128];
    int rcnt = 0;
    for (int i = 0; i < g_nprimes && g_primes_list[i] <= 2000; i++) {
        uint64_t sp = g_primes_list[i];
        if ((u128)sp * sp > n) break;
        while ((n % sp) == 0) { raw[rcnt++] = (u128)sp; n /= sp; }
    }
    if (n > 1) {
        if (n < 4000000ULL) raw[rcnt++] = n;
        else factor_rec128(n, raw, &rcnt);
    }
    if (rcnt == 0) return 0;
    qsort(raw, (size_t)rcnt, sizeof(u128), cmp_u128);
    int nf = 0;
    for (int i = 0; i < rcnt; i++) {
        if (nf > 0 && facs[nf - 1].p == raw[i]) facs[nf - 1].e++;
        else facs[nf++] = (Fac128){raw[i], 1};
    }
    return nf;
}

static int get_divisors64(uint64_t n, uint64_t *divs) {
    Fac64 facs[32];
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

static int get_divisors128(u128 n, u128 *divs) {
    Fac128 facs[64];
    int nf = factor128(n, facs);
    int nd = 1; divs[0] = 1;
    for (int i = 0; i < nf; i++) {
        int cur = nd; u128 pp = 1;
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
    Fac64 facs[32]; int nf = factor64(n, facs);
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
            int nd = get_divisors64(q / 4, D1);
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
        int nd1 = get_divisors64(m1, D1);

        /* (1b) & (2a) */
        for (int j = 0; j < nd1; j++) {
            uint64_t a = D1[j], b = m1 / a;
            if (b < a || gcd64(a, b) > 1) continue;
            int nd2 = get_divisors64(a + b, D2);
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
                u128 s128 = (u128)E + (u128)4 * b * bd;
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
        /* (2c) */
        for (int j = 0; j < nd1; j++) {
            uint64_t b = D1[j];
            u128 val128 = (u128)4 * b * m1 + 1;
            if (val128 >= (((u128)1) << 63)) continue;
            int nd2 = get_divisors64((uint64_t)val128, D2);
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
    return 1;
}

/* ---------- Exact 128-Bit Witness Solver ---------- */

typedef struct { int e; u128 a, b, c, d; } Witness128;

static int find_pair_mod_e128(u128 M, int e, Witness128 *w) {
    u128 *divs = (u128 *)malloc(MAX_DIVS * sizeof(u128));
    if (!divs) { fprintf(stderr, "OOM divs128\n"); exit(97); }
    int nd = get_divisors128(M, divs);
    int head[E_MAX + 1];
    int *nxt = (int *)malloc((size_t)(nd > 0 ? nd : 1) * sizeof(int));
    if (!nxt) { free(divs); fprintf(stderr, "OOM nxt\n"); exit(97); }
    for (int r = 0; r < e; r++) head[r] = -1;
    for (int i = 0; i < nd; i++) {
        int r = (int)(divs[i] % (u128)e);
        nxt[i] = head[r];
        head[r] = i;
    }
    int found = 0;
    for (int r = 0; r <= e / 2 && !found; r++) {
        int ia = head[r]; if (ia < 0) continue;
        int comp = (r == 0) ? 0 : (e - r);
        int ib0 = head[comp]; if (ib0 < 0) continue;
        for (int i = ia; i >= 0 && !found; i = nxt[i]) {
            u128 a = divs[i], q = M / a;
            int sj = (r == comp) ? i : ib0;
            for (int j = sj; j >= 0; j = nxt[j]) {
                u128 b = divs[j];
                if (b <= q && (q % b) == 0) {
                    u128 a0 = (a <= b) ? a : b;
                    u128 b0 = (a <= b) ? b : a;
                    w->e = e; w->a = a0; w->b = b0; w->d = q / b; w->c = (a0 + b0) / (u128)e;
                    found = 1;
                    break;
                }
            }
        }
    }
    free(divs);
    free(nxt);
    return found;
}

static int verify_witness128(u128 p, const Witness128 *w, int wtype) {
    if (p == 0 || w->e <= 0 || w->a == 0 || w->b == 0 || w->c == 0 || w->d == 0) return 0;
    if (w->a + w->b != w->c * (u128)w->e) return 0;
    u128 rhs = (wtype == 1) ? (p * (u128)w->e + 1) : (p + (u128)w->e);
    /* Check 4 * a * b * d == rhs sequentially by exact division to prevent u128 overflow */
    if ((rhs & 3) != 0) return 0;
    u128 t = rhs >> 2;
    if ((t % w->a) != 0) return 0;
    t /= w->a;
    if ((t % w->b) != 0) return 0;
    t /= w->b;
    return t == w->d;
}

static int solve_es_prime128(u128 p, Witness128 *wit, int *wtype) {
    for (int e = 3; e <= E_MAX; e += 4) {
        u128 Ke = (p + (u128)e) >> 2;
        if (find_pair_mod_e128(Ke, e, wit)) {
            *wtype = 2;
            if (!verify_witness128(p, wit, 2)) {
                char bp[64];
                fprintf(stderr, "FATAL WITNESS ASSERT (Type II) p=%s e=%d\n", u128_to_str(p, bp), e);
                exit(99);
            }
            return 1;
        }
        u128 Me = (p * (u128)e + 1) >> 2;
        if (find_pair_mod_e128(Me, e, wit)) {
            *wtype = 1;
            if (!verify_witness128(p, wit, 1)) {
                char bp[64];
                fprintf(stderr, "FATAL WITNESS ASSERT (Type I) p=%s e=%d\n", u128_to_str(p, bp), e);
                exit(99);
            }
            return 1;
        }
    }
    return 0;
}

/* ---------- Streaming G_9(31) -> G_10(31, 47) Slice Lifter ---------- */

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
    for (size_t j = job->j0; j < job->j1; j++) {
        if (alive[j] && Sd[fast_mod(R[j], d, mu)]) {
            alive[j] = 0;
            k++;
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
    double gain_vs_g9;
    double elapsed_s;
} LiftCkpt;

typedef struct {
    uint64_t G9, G10;
    uint32_t m9, m10;
    int nR9_total, b_start, b_end;
    size_t nR10_init, nR10_final;
    uint64_t cum_killed;
    int n_comp_divs;
    int s_m10_killed;
    double lift_s;
    LiftCkpt cps[6];
    int n_cp;
    uint64_t *R10;
} LiftedSlice;

static LiftedSlice load_and_lift_g10_slice(const char *wpath, int req_start, int req_end,
                                           uint32_t m10, uint64_t max_kill_d, int verbose) {
    double t0 = now_sec();
    LiftedSlice out;
    memset(&out, 0, sizeof(out));
    out.m10 = m10;

    FILE *fp = fopen(wpath, "rb");
    if (!fp) { fprintf(stderr, "Cannot open wheel %s\n", wpath); exit(1); }
    uint64_t magic = 0, G9 = 0;
    uint32_t m9 = 0, nR9_u32 = 0;
    if (fread(&magic, sizeof(uint64_t), 1, fp) != 1 || magic != WHEEL_MAGIC ||
        fread(&G9, sizeof(uint64_t), 1, fp) != 1 ||
        fread(&m9, sizeof(uint32_t), 1, fp) != 1 ||
        fread(&nR9_u32, sizeof(uint32_t), 1, fp) != 1) {
        fprintf(stderr, "Invalid wheel header in %s\n", wpath); exit(1);
    }
    if ((G9 % m10) == 0) {
        fprintf(stderr, "Base wheel G9 already divisible by m10=%u\n", m10); exit(2);
    }
    int nR9 = (int)nR9_u32;
    int b0 = (req_start < 0) ? 0 : req_start;
    int b1 = (req_end <= 0 || req_end > nR9) ? nR9 : req_end;
    if (b0 >= b1) { fprintf(stderr, "Bad base range [%d,%d)\n", b0, b1); exit(2); }
    int n_base = b1 - b0;

    if (es_fseek64(fp, 24LL + 8LL * (int64_t)b0, SEEK_SET) != 0) {
        fprintf(stderr, "Seek failed\n"); exit(1);
    }
    uint64_t *R9 = (uint64_t *)malloc((size_t)n_base * sizeof(uint64_t));
    if (!R9 || fread(R9, sizeof(uint64_t), (size_t)n_base, fp) != (size_t)n_base) {
        fprintf(stderr, "Failed reading R9 slice\n"); exit(1);
    }
    fclose(fp);

    uint8_t *Sm10 = (uint8_t *)malloc(m10);
    build_salez7_filter(m10, Sm10);
    uint32_t surv_vals[1024];
    int n_surv = 0;
    for (uint32_t a = 0; a < m10; a++) {
        if (!Sm10[a]) surv_vals[n_surv++] = a;
    }

    uint64_t G10 = G9 * (uint64_t)m10;
    double slice_frac = (double)n_base / (double)nR9;
    double g9_gap = (double)G9 / (double)nR9;
    size_t n_init = (size_t)n_base * (size_t)n_surv;

    uint64_t *R = (uint64_t *)malloc(n_init * sizeof(uint64_t));
    uint8_t *alive = (uint8_t *)malloc(n_init);
    if (!R || !alive) { fprintf(stderr, "OOM lifting slice n_init=%zu\n", n_init); exit(3); }
    memset(alive, 1, n_init);

    uint64_t invG = modinv_u64(G9 % m10, m10);
    size_t idx = 0;
    for (int i = 0; i < n_base; i++) {
        uint64_t r = R9[i];
        uint64_t rmod = r % m10;
        for (int s = 0; s < n_surv; s++) {
            uint64_t a = surv_vals[s];
            uint64_t diff = (a + m10 - rmod) % m10;
            uint64_t k = (diff * invG) % m10;
            R[idx++] = r + k * G9;
        }
    }
    free(R9);
    free(Sm10);

    /* Enumerate new composite divisors d | (G10/24) with d > m10, d % m10 == 0, d <= max_kill_d */
    uint64_t divs[2048];
    int nd = get_divisors64(G10 / 24ULL, divs);
    uint64_t comp_d[1024];
    int n_comp = 0;
    for (int i = 0; i < nd; i++) {
        uint64_t d = divs[i];
        if (d > m10 && (d % m10) == 0 && d <= max_kill_d) {
            comp_d[n_comp++] = d;
        }
    }
    qsort(comp_d, (size_t)n_comp, sizeof(uint64_t), cmp_u64);

    const uint64_t thresholds[5] = {10000ULL, 100000ULL, 1000000ULL, 10000000ULL, max_kill_d};
    int n_cp = 0;
    double init_gap = ((double)G10 * slice_frac) / (double)n_init;
    out.cps[n_cp++] = (LiftCkpt){m10, 0, n_init, 0, init_gap, init_gap / g9_gap, now_sec() - t0};
    int next_th = 0;
    while (next_th < 4 && thresholds[next_th] >= max_kill_d) next_th++;

    size_t cur_n = n_init;
    uint64_t cum_killed = 0;
    for (int di = 0; di < n_comp; di++) {
        uint64_t d = comp_d[di];
        while (next_th < 4 && d > thresholds[next_th]) {
            size_t w = 0;
            for (size_t j = 0; j < cur_n; j++) {
                if (alive[j]) R[w++] = R[j];
            }
            cur_n = w;
            memset(alive, 1, cur_n);
            double gap = ((double)G10 * slice_frac) / (double)cur_n;
            double el = now_sec() - t0;
            out.cps[n_cp++] = (LiftCkpt){thresholds[next_th], di, cur_n, cum_killed, gap, gap / g9_gap, el};
            if (verbose) {
                printf("  [LIFT d <= %8llu] divs=%3d | alive=%8zu | killed=%8llu | proj_gap=%9.2f (%.4fx vs G9) | t=%.2fs\n",
                       (unsigned long long)thresholds[next_th], di, cur_n,
                       (unsigned long long)cum_killed, gap, gap / g9_gap, el);
                fflush(stdout);
            }
            next_th++;
        }

        uint8_t *Sd = (uint8_t *)malloc((size_t)d);
        if (!Sd) { fprintf(stderr, "OOM Sd d=%llu\n", (unsigned long long)d); exit(4); }
        build_salez7_filter((uint32_t)d, Sd);

        uint64_t mu = barrett_mu(d);
        pthread_t ths[MAX_THREADS];
        MarkJob jobs[MAX_THREADS];
        size_t chunk = (cur_n + (size_t)g_num_threads - 1) / (size_t)g_num_threads;
        for (int t = 0; t < g_num_threads; t++) {
            size_t j0 = (size_t)t * chunk;
            size_t j1 = j0 + chunk;
            if (j0 > cur_n) j0 = cur_n;
            if (j1 > cur_n) j1 = cur_n;
            jobs[t] = (MarkJob){R, alive, j0, j1, d, mu, Sd, 0};
            pthread_create(&ths[t], NULL, mark_worker, &jobs[t]);
        }
        for (int t = 0; t < g_num_threads; t++) {
            pthread_join(ths[t], NULL);
            cum_killed += jobs[t].killed;
        }
        free(Sd);
    }

    size_t w = 0;
    for (size_t j = 0; j < cur_n; j++) {
        if (alive[j]) R[w++] = R[j];
    }
    cur_n = w;
    free(alive);

    double fin_gap = ((double)G10 * slice_frac) / (double)cur_n;
    double fin_el = now_sec() - t0;
    out.cps[n_cp++] = (LiftCkpt){max_kill_d, n_comp, cur_n, cum_killed, fin_gap, fin_gap / g9_gap, fin_el};
    if (verbose) {
        printf("  [LIFT FINAL <= %8llu] divs=%3d | alive=%8zu | killed=%8llu | proj_gap=%9.2f (%.4fx vs G9) | t=%.2fs\n",
               (unsigned long long)max_kill_d, n_comp, cur_n,
               (unsigned long long)cum_killed, fin_gap, fin_gap / g9_gap, fin_el);
        fflush(stdout);
    }

    out.G9 = G9; out.G10 = G10;
    out.m9 = m9; out.nR9_total = nR9;
    out.b_start = b0; out.b_end = b1;
    out.nR10_init = n_init; out.nR10_final = cur_n;
    out.cum_killed = cum_killed;
    out.n_comp_divs = n_comp;
    out.s_m10_killed = (int)m10 - n_surv;
    out.lift_s = fin_el;
    out.n_cp = n_cp;
    out.R10 = R;
    return out;
}

/* ---------- Density-Ranked Filters & 4-Way Fused Word-OR ---------- */

typedef struct {
    uint32_t q;
    uint32_t invG;
    uint32_t r2_64;      /* (2^64) mod q for division-free 128-bit mod q */
    uint32_t g_mod;      /* G mod q for hot progression residue evaluation */
    uint64_t mu;         /* floor(2^64 / q) for Barrett fast_mod */
    uint8_t *S;
    uint64_t *base_pat;  /* length 2*q + 2 words */
    double density;
} PrimeFilter;

static PrimeFilter *g_sieve_pf = NULL;
static int g_n_sieve_pf = 0;
static PrimeFilter *g_casc_pf = NULL;
static int g_n_casc_pf = 0;

static inline uint32_t mod128_barrett(u128 n, const PrimeFilter *pf) {
    uint64_t lo = (uint64_t)n;
    uint64_t hi = (uint64_t)(n >> 64);
    uint64_t q = pf->q, mu = pf->mu;
    uint64_t r_lo = fast_mod(lo, q, mu);
    if (hi == 0) return (uint32_t)r_lo;
    uint64_t r_hi = (hi < q) ? hi : fast_mod(hi, q, mu);
    return (uint32_t)fast_mod(r_hi * (uint64_t)pf->r2_64 + r_lo, q, mu);
}

static int verify_mod128_barrett(void) {
    uint64_t s = 0xD1B54A32D192ED03ULL;
    uint64_t G_test = 86357465234040ULL;
    for (int i = 0; i < 10000; i++) {
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        uint32_t q = (uint32_t)g_primes_list[2 + (s % 1000)]; /* primes in [5, ~8000] */
        if (q > 8000) q = 7919;
        PrimeFilter pf;
        memset(&pf, 0, sizeof(pf));
        pf.q = q;
        pf.r2_64 = (uint32_t)((((u128)1) << 64) % (u128)q);
        pf.g_mod = (uint32_t)(G_test % q);
        pf.mu = barrett_mu(q);

        uint64_t hi = 0, lo = 0;
        if (i % 4 == 0) hi = 0;
        else if (i % 4 == 1) hi = 1;
        else if (i % 4 == 2) hi = 5;
        else hi = 123456ULL;
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        if (i == 0) lo = 0;
        else if (i == 1) lo = UINT64_MAX;
        else lo = s;
        u128 n = (((u128)hi) << 64) | (u128)lo;
        uint32_t got = mod128_barrett(n, &pf);
        uint32_t exp = (uint32_t)(n % (u128)q);
        if (got != exp) {
            fprintf(stderr, "MOD128_BARRETT FAIL i=%d q=%u got=%u exp=%u\n", i, q, got, exp);
            return 0;
        }
        uint64_t r0 = lo % G_test;
        uint64_t k = (i % 3 == 0) ? 0ULL : (i % 3 == 1) ? 1000000000000ULL : (s % 2000000ULL);
        uint32_t r0_fast = (uint32_t)fast_mod(r0, q, pf.mu);
        uint32_t got_k = (uint32_t)fast_mod((uint64_t)r0_fast + k * (uint64_t)pf.g_mod, q, pf.mu);
        uint32_t exp_k = (uint32_t)(((u128)r0 + (u128)k * (u128)G_test) % (u128)q);
        if (got_k != exp_k) {
            fprintf(stderr, "FAST_K_MOD FAIL i=%d q=%u k=%llu got=%u exp=%u\n",
                    i, q, (unsigned long long)k, got_k, exp_k);
            return 0;
        }
    }
    return 1;
}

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

static int verify_word_or_parity(uint64_t G, const uint64_t *R_slice, size_t n_slice) {
    int nf = g_n_sieve_pf;
    uint64_t *bits = (uint64_t *)es_aligned_malloc(CHUNK_WORDS * sizeof(uint64_t), 64);
    uint64_t *ref  = (uint64_t *)es_aligned_malloc(CHUNK_WORDS * sizeof(uint64_t), 64);
    uint64_t **local_pats = (uint64_t **)malloc((size_t)(nf > 0 ? nf : 1) * sizeof(uint64_t *));
    uint32_t *pos_q = (uint32_t *)malloc((size_t)(nf > 0 ? nf : 1) * sizeof(uint32_t));
    for (int fi = 0; fi < nf; fi++) {
        local_pats[fi] = (uint64_t *)es_aligned_malloc(((size_t)g_sieve_pf[fi].q + 4) * sizeof(uint64_t), 64);
    }
    size_t step = (n_slice > 50) ? (n_slice / 50) : 1;
    int checked = 0;
    for (size_t ri = 0; ri < n_slice && checked < 50; ri += step, checked++) {
        uint64_t r0 = R_slice[ri];
        for (int fi = 0; fi < nf; fi++) {
            build_local_pattern(g_sieve_pf[fi].q, g_sieve_pf[fi].invG,
                                g_sieve_pf[fi].base_pat, r0, local_pats[fi]);
            pos_q[fi] = 0;
        }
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
                fprintf(stderr, "FUSED4 WORD-OR PARITY FAIL at ri=%zu chk=%d\n", ri, chk);
                return 0;
            }
        }
    }
    for (int fi = 0; fi < nf; fi++) es_aligned_free(local_pats[fi]);
    free(local_pats); free(pos_q);
    es_aligned_free(bits); es_aligned_free(ref);
    printf("  4-Way Fused Word-OR parity self-test: %d/%d residues (x2 chunks) EXACT!\n", checked, checked);
    return 1;
}

/* ---------- Multithreaded 128-Bit Worker ---------- */

typedef struct { u128 p; int min_e; int type; Witness128 w; } SurvRec;

typedef struct {
    u128 n_max;
    uint64_t G;
    const uint64_t *R_slice;
    size_t n_slice;
    uint64_t q_cascade;
    int first_n;
    int dump_witnesses;
    size_t next_ri, done_ri;
    int next_pct;
    double t_sieve_start;
} Shared;

typedef struct {
    Shared *sh;
    uint64_t raw_cands, squares_skipped, after_casc, primes_solved, gt64_primes, unresolved;
    double t_prep, t_sieve, t_casc, t_solve;
    SurvRec top[TOP_K];
    int n_top;
    SurvRec *all_wits;
    size_t n_all_wits, cap_all_wits;
} WorkerArg;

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

static void *sieve_worker(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    Shared *sh = wa->sh;
    u128 n_max = sh->n_max;
    uint64_t G = sh->G, q_casc = sh->q_cascade;
    int nf = g_n_sieve_pf;
    int first_n = sh->first_n;
    if (first_n > g_n_casc_pf) first_n = g_n_casc_pf;
    if (first_n > 64) first_n = 64;
    if (first_n < 0) first_n = 0;
    size_t total_r = sh->n_slice;

    uint64_t *bits = (uint64_t *)es_aligned_malloc(CHUNK_WORDS * sizeof(uint64_t), 64);
    uint64_t **local_pats = (uint64_t **)malloc((size_t)(nf > 0 ? nf : 1) * sizeof(uint64_t *));
    uint32_t *pos_q = (uint32_t *)malloc((size_t)(nf > 0 ? nf : 1) * sizeof(uint32_t));
    uint32_t r0_fast[64];
    for (int fi = 0; fi < nf; fi++) {
        local_pats[fi] = (uint64_t *)es_aligned_malloc(((size_t)g_sieve_pf[fi].q + 4) * sizeof(uint64_t), 64);
    }

    for (;;) {
        size_t ri = __atomic_fetch_add(&sh->next_ri, 1, __ATOMIC_RELAXED);
        if (ri >= total_r) break;
        uint64_t r0 = sh->R_slice[ri];
        if ((u128)r0 <= n_max) {
            uint64_t total_k = (uint64_t)((n_max - (u128)r0) / (u128)G) + 1ULL;
            double tp0 = now_sec();
            for (int fi = 0; fi < nf; fi++) {
                build_local_pattern(g_sieve_pf[fi].q, g_sieve_pf[fi].invG,
                                    g_sieve_pf[fi].base_pat, r0, local_pats[fi]);
                pos_q[fi] = 0;
            }
            for (int ci = 0; ci < first_n; ci++) {
                r0_fast[ci] = (uint32_t)fast_mod(r0, g_casc_pf[ci].q, g_casc_pf[ci].mu);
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
                wa->t_sieve += now_sec() - t0;

                for (uint64_t wi = 0; wi < n_words; wi++) {
                    uint64_t w = ~bits[wi];
                    while (w) {
                        int b = __builtin_ctzll(w);
                        w &= w - 1ULL;
                        uint64_t k = k0 + (wi << 6) + (uint64_t)b;
                        u128 n = (u128)r0 + (u128)k * (u128)G;
                        if (n <= (u128)q_casc || n > n_max) continue;
                        wa->raw_cands++;

                        double tc0 = now_sec();
                        int trapped = 0;
                        if (k <= 1000000000000ULL) {
                            for (int ci = 0; ci < first_n; ci++) {
                                uint32_t rem = (uint32_t)fast_mod(
                                    (uint64_t)r0_fast[ci] + k * (uint64_t)g_casc_pf[ci].g_mod,
                                    g_casc_pf[ci].q, g_casc_pf[ci].mu);
                                if (g_casc_pf[ci].S[rem]) { trapped = 1; break; }
                            }
                        } else {
                            for (int ci = 0; ci < first_n; ci++) {
                                if (g_casc_pf[ci].S[mod128_barrett(n, &g_casc_pf[ci])]) { trapped = 1; break; }
                            }
                        }
                        if (trapped) { wa->t_casc += now_sec() - tc0; continue; }
                        if (is_square128(n)) { wa->squares_skipped++; wa->t_casc += now_sec() - tc0; continue; }
                        for (int ci = first_n; ci < g_n_casc_pf; ci++) {
                            if (g_casc_pf[ci].S[mod128_barrett(n, &g_casc_pf[ci])]) { trapped = 1; break; }
                        }
                        wa->t_casc += now_sec() - tc0;
                        if (trapped) continue;
                        wa->after_casc++;

                        double ts0 = now_sec();
                        if (!is_prime128(n)) { wa->t_solve += now_sec() - ts0; continue; }
                        wa->primes_solved++;
                        if (n > (u128)UINT64_MAX) wa->gt64_primes++;
                        Witness128 wit;
                        memset(&wit, 0, sizeof(wit));
                        int wtype = 0;
                        int ok = solve_es_prime128(n, &wit, &wtype);
                        wa->t_solve += now_sec() - ts0;
                        if (!ok) {
                            wa->unresolved++;
                            char bp[64];
                            fprintf(stderr, "UNRESOLVED p=%s\n", u128_to_str(n, bp));
                        } else {
                            SurvRec rec = {n, wit.e, wtype, wit};
                            insert_top(wa->top, &wa->n_top, &rec);
                            if (sh->dump_witnesses) {
                                if (wa->n_all_wits == wa->cap_all_wits) {
                                    size_t ncap = (wa->cap_all_wits == 0) ? 1024 : wa->cap_all_wits * 2;
                                    SurvRec *nb = (SurvRec *)realloc(wa->all_wits, ncap * sizeof(SurvRec));
                                    if (!nb) { fprintf(stderr, "OOM all_wits\n"); exit(98); }
                                    wa->all_wits = nb;
                                    wa->cap_all_wits = ncap;
                                }
                                wa->all_wits[wa->n_all_wits++] = rec;
                            }
                        }
                    }
                }
            }
        }
        size_t done = __atomic_add_fetch(&sh->done_ri, 1, __ATOMIC_RELAXED);
        if (total_r >= 50000) {
            int pct = (int)((done * 100ULL) / total_r);
            int nxt = __atomic_load_n(&sh->next_pct, __ATOMIC_RELAXED);
            if (pct >= nxt && __atomic_compare_exchange_n(&sh->next_pct, &nxt, nxt + 25, 0,
                                                          __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
                printf("  [sieve %3d%%] done=%zu/%zu elapsed=%.2fs\n",
                       pct, done, total_r, now_sec() - sh->t_sieve_start);
                fflush(stdout);
            }
        }
    }

    for (int fi = 0; fi < nf; fi++) es_aligned_free(local_pats[fi]);
    free(local_pats); free(pos_q);
    es_aligned_free(bits);
    return NULL;
}

static int verify_128_selftest(void) {
    /* Verify mulmod128, is_square128, is_prime128 across 2^64 boundary */
    u128 p64 = ((u128)1 << 64) - 59; /* largest 64-bit prime */
    u128 p65 = ((u128)1 << 64) + 13; /* 2^64 + 13 is prime */
    if (!is_prime128(p64) || !is_prime128(p65)) return 0;
    if (is_prime128(p64 * p65)) return 0;
    u128 root = ((u128)1 << 63) + 987654321ULL;
    u128 sq = root * root; /* ~2^126 < 2^128 */
    if (!is_square128(sq) || is_square128(sq - 1) || is_square128(sq + 1)) return 0;
    u128 sq64 = p64 * p64; /* < 2^128 */
    if (!is_square128(sq64) || is_square128(sq64 - 1) || is_square128(sq64 + 1)) return 0;
    u128 big = (u128)10000000000000000000ULL * (u128)1000ULL; /* 10^22 */
    u128 m = big + 39;
    u128 a = big / 3 + 17;
    u128 b = big / 7 + 91;
    /* Cross-check mulmod128 against overflow-free Russian-peasant oracle */
    u128 ref = 0, aa = a % m, bb = b % m;
    while (bb > 0) {
        if (bb & 1) ref = addmod128(ref, aa, m);
        aa = addmod128(aa, aa, m);
        bb >>= 1;
    }
    if (mulmod128(a, b, m) != ref) return 0;
    if (mulmod128(m - 1, m - 1, m) != 1) return 0;
    /* Also verify fast 2-split path (2^64 <= m < 2^68) against Russian-peasant */
    u128 m66 = ((u128)1 << 66) + 99;
    u128 a66 = ((u128)1 << 65) + 1234567;
    u128 b66 = ((u128)1 << 65) + 7654321;
    u128 ref66 = 0; aa = a66 % m66; bb = b66 % m66;
    while (bb > 0) {
        if (bb & 1) ref66 = addmod128(ref66, aa, m66);
        aa = addmod128(aa, aa, m66);
        bb >>= 1;
    }
    if (mulmod128(a66, b66, m66) != ref66) return 0;
    return 1;
}

int main(int argc, char **argv) {
    const char *env_th = getenv("ES_THREADS");
    if (env_th && env_th[0] != '\0') {
        int nt = atoi(env_th);
        if (nt < 1 || nt > MAX_THREADS) {
            fprintf(stderr, "Invalid ES_THREADS=%s (must be in [1, %d])\n", env_th, MAX_THREADS);
            return 2;
        }
        g_num_threads = nt;
    }
    init_primes();
    if (!verify_published_filters()) { fprintf(stderr, "Salez parity fail\n"); return 1; }
    if (!verify_barrett()) return 1;
    if (!verify_128_selftest()) { fprintf(stderr, "128-bit selftest fail\n"); return 1; }
    if (!verify_mod128_barrett()) { fprintf(stderr, "mod128_barrett selftest fail\n"); return 1; }
    printf("  Stage 23 startup checks PASSED: Salez S_5..S_37 10/10 | Barrett 10000/10000 | u128 OK | mod128_barrett 10000/10000\n");
    fflush(stdout);

    if (argc >= 8 && strcmp(argv[1], "--lift-stats") == 0) {
        const char *wpath = argv[2];
        uint32_t m10 = (uint32_t)strtoul(argv[3], NULL, 10);
        int b0 = atoi(argv[4]);
        int b1 = atoi(argv[5]);
        uint64_t max_kill_d = strtoull(argv[6], NULL, 10);
        const char *json_out = argv[7];
        printf("=== G_10(*, %u) STREAMING SLICE LIFT STATS [%d, %d) max_kill_d=%llu ===\n",
               m10, b0, b1, (unsigned long long)max_kill_d);
        LiftedSlice ls = load_and_lift_g10_slice(wpath, b0, b1, m10, max_kill_d, 1);
        double frac = (double)(ls.b_end - ls.b_start) / (double)ls.nR9_total;
        double proj_R10 = (double)ls.nR10_final / frac;
        double proj_gap = (double)ls.G10 / proj_R10;
        double proj_full_lift_s = ls.lift_s / frac;
        double g9_gap = (double)ls.G9 / (double)ls.nR9_total;

        FILE *jf = fopen(json_out, "w");
        if (!jf) { fprintf(stderr, "Cannot write %s\n", json_out); return 2; }
        fprintf(jf, "{\n");
        const char *wbase = strrchr(wpath, '/');
        const char *wbase2 = strrchr(wpath, '\\');
        if (wbase2 && (!wbase || wbase2 > wbase)) wbase = wbase2;
        wbase = wbase ? (wbase + 1) : wpath;
        fprintf(jf, "  \"base_wheel\": \"%s\",\n", wbase);
        fprintf(jf, "  \"m9\": %u, \"m10\": %u,\n", ls.m9, ls.m10);
        fprintf(jf, "  \"G_9\": %llu, \"G_10\": %llu,\n",
                (unsigned long long)ls.G9, (unsigned long long)ls.G10);
        fprintf(jf, "  \"base_slice\": [%d, %d], \"nR9_total\": %d, \"slice_frac\": %.6f,\n",
                ls.b_start, ls.b_end, ls.nR9_total, frac);
        fprintf(jf, "  \"g9_mean_gap\": %.4f,\n", g9_gap);
        fprintf(jf, "  \"s_m10_killed\": %d,\n", ls.s_m10_killed);
        fprintf(jf, "  \"slice_R10_init\": %zu, \"slice_R10_final\": %zu,\n",
                ls.nR10_init, ls.nR10_final);
        fprintf(jf, "  \"slice_comp_killed\": %llu,\n", (unsigned long long)ls.cum_killed);
        fprintf(jf, "  \"slice_comp_kill_pct\": %.4f,\n",
                100.0 * (double)ls.cum_killed / (double)ls.nR10_init);
        fprintf(jf, "  \"projected_full_R10\": %.0f,\n", proj_R10);
        fprintf(jf, "  \"projected_mean_gap\": %.2f,\n", proj_gap);
        fprintf(jf, "  \"projected_gain_vs_g9\": %.6f,\n", proj_gap / g9_gap);
        fprintf(jf, "  \"projected_flat_wheel_bytes\": %.0f,\n", proj_R10 * 8.0 + 24.0);
        fprintf(jf, "  \"slice_lift_wall_s\": %.4f,\n", ls.lift_s);
        fprintf(jf, "  \"projected_full_lift_s\": %.2f,\n", proj_full_lift_s);
        fprintf(jf, "  \"max_kill_d\": %llu, \"comp_divs_applied\": %d,\n",
                (unsigned long long)max_kill_d, ls.n_comp_divs);
        fprintf(jf, "  \"checkpoints\": [\n");
        for (int i = 0; i < ls.n_cp; i++) {
            double p_r10 = (double)ls.cps[i].n_alive / frac;
            fprintf(jf,
                    "    {\"d_le\": %llu, \"divs\": %d, \"slice_alive\": %zu, \"proj_R10\": %.0f, "
                    "\"cum_killed\": %llu, \"proj_gap\": %.2f, \"gain_vs_g9\": %.6f, \"elapsed_s\": %.3f}%s\n",
                    (unsigned long long)ls.cps[i].threshold, ls.cps[i].n_divs, ls.cps[i].n_alive, p_r10,
                    (unsigned long long)ls.cps[i].cum_killed, ls.cps[i].mean_gap,
                    ls.cps[i].gain_vs_g9, ls.cps[i].elapsed_s, (i + 1 < ls.n_cp) ? "," : "");
        }
        fprintf(jf, "  ]\n}\n");
        fclose(jf);
        printf("  Saved %s | proj |R_10|=%.0f (flat=%.2f GB) | proj gap=%.2f (%.4fx vs G9)\n",
               json_out, proj_R10, (proj_R10 * 8.0 + 24.0) / 1e9, proj_gap, proj_gap / g9_gap);
        free(ls.R10);
        return 0;
    }

    if (argc >= 14 && strcmp(argv[1], "--run") == 0) {
        u128 n_max          = parse_u128(argv[2]);
        const char *wpath   = argv[3];
        uint32_t m10        = (uint32_t)strtoul(argv[4], NULL, 10);
        uint64_t max_kill_d = strtoull(argv[5], NULL, 10);
        int n_sieve         = atoi(argv[6]);
        int first_n         = atoi(argv[7]);
        uint32_t q_pool     = (uint32_t)strtoul(argv[8], NULL, 10);
        uint32_t q_casc     = (uint32_t)strtoul(argv[9], NULL, 10);
        int b0              = atoi(argv[10]);
        int b1              = atoi(argv[11]);
        const char *json_out = argv[12];
        const char *tsv_out  = argv[13];

        if (argc >= 15) {
            int nt = atoi(argv[14]);
            if (nt < 1 || nt > MAX_THREADS) {
                fprintf(stderr, "Invalid threads=%s (must be in [1, %d])\n", argv[14], MAX_THREADS);
                return 2;
            }
            g_num_threads = nt;
        }

        if (first_n < 0 || first_n > 64) {
            fprintf(stderr, "Invalid first_n=%d (must be in [0, 64])\n", first_n);
            return 2;
        }

        char bnmax[64];
        u128_to_str(n_max, bnmax);
        printf("==========================================================================\n");
        printf("STAGE 23: HETEROGENEOUS G_10(*,%u) BARRETT HYBRID 64/128-BIT <= %s\n", m10, bnmax);
        printf("  Base slice [%d, %d) | threads=%d | max_kill_d=%llu | n_sieve=%d first_n=%d q_pool=%u q_casc=%u\n",
               b0, b1, g_num_threads, (unsigned long long)max_kill_d, n_sieve, first_n, q_pool, q_casc);
        printf("==========================================================================\n");
        fflush(stdout);

        LiftedSlice ls = load_and_lift_g10_slice(wpath, b0, b1, m10, max_kill_d, 1);
        double frac = (double)(ls.b_end - ls.b_start) / (double)ls.nR9_total;
        uint64_t G = ls.G10;

        /* Startup small-prime guard up to q_casc */
        int sp_ok = 0;
        for (uint64_t p = 25; p <= q_casc; p += 24) {
            if (!is_prime128((u128)p)) continue;
            Witness128 wit; int wt;
            if (!solve_es_prime128((u128)p, &wit, &wt)) {
                fprintf(stderr, "SMALL PRIME FAIL p=%llu\n", (unsigned long long)p); return 1;
            }
            sp_ok++;
        }
        printf("  Startup small-prime guard PASSED: %d/%d primes <= %u\n", sp_ok, sp_ok, q_casc);

        /* Build density-ranked Stage A + Stage B filters skipping primes dividing G_10 */
        PrimeFilter *pool = (PrimeFilter *)malloc(2048 * sizeof(PrimeFilter));
        PrimeFilter *gt_pool = (PrimeFilter *)malloc(2048 * sizeof(PrimeFilter));
        int n_pool = 0, n_gt_pool = 0;
        for (int pi = 0; pi < g_nprimes && g_primes_list[pi] <= q_casc; pi++) {
            uint32_t q = (uint32_t)g_primes_list[pi];
            if (q <= 3 || (G % q) == 0) continue;
            uint8_t *Sq = (uint8_t *)malloc(q);
            build_salez7_filter(q, Sq);
            int cnt = 0; for (uint32_t r = 0; r < q; r++) cnt += Sq[r];
            uint32_t r2 = (uint32_t)((((u128)1) << 64) % (u128)q);
            uint32_t gmod = (uint32_t)(G % q);
            uint64_t mu = barrett_mu(q);
            PrimeFilter pf = {q, (uint32_t)modinv_u64(G % q, q), r2, gmod, mu, Sq, NULL, (double)cnt / (double)q};
            if (q <= q_pool) pool[n_pool++] = pf;
            else gt_pool[n_gt_pool++] = pf;
        }
        qsort(pool, (size_t)n_pool, sizeof(PrimeFilter), cmp_pf_desc);
        if (n_sieve > n_pool) n_sieve = n_pool;
        if (n_sieve < 0) n_sieve = 0;

        g_sieve_pf = (PrimeFilter *)malloc((size_t)(n_sieve > 0 ? n_sieve : 1) * sizeof(PrimeFilter));
        g_casc_pf  = (PrimeFilter *)malloc((size_t)(n_pool - n_sieve + n_gt_pool + 1) * sizeof(PrimeFilter));
        g_n_sieve_pf = 0; g_n_casc_pf = 0;
        double surv_A = 1.0;
        for (int i = 0; i < n_sieve; i++) {
            PrimeFilter pf = pool[i];
            pf.base_pat = (uint64_t *)malloc((size_t)(2 * pf.q + 2) * sizeof(uint64_t));
            build_base_pattern(pf.q, G, pf.S, pf.base_pat);
            g_sieve_pf[g_n_sieve_pf++] = pf;
            surv_A *= (1.0 - pf.density);
        }
        qsort(g_sieve_pf, (size_t)g_n_sieve_pf, sizeof(PrimeFilter), cmp_pf_q_asc);
        for (int i = n_sieve; i < n_pool; i++) g_casc_pf[g_n_casc_pf++] = pool[i];
        qsort(g_casc_pf, (size_t)g_n_casc_pf, sizeof(PrimeFilter), cmp_pf_desc);
        for (int i = 0; i < n_gt_pool; i++) g_casc_pf[g_n_casc_pf++] = gt_pool[i];
        free(pool); free(gt_pool);
        if (first_n > g_n_casc_pf) first_n = g_n_casc_pf;
        printf("  Filters ready: StageA=%d (est_surv=%.4e) | StageB=%d (first_n=%d pre-sq)\n",
               g_n_sieve_pf, surv_A, g_n_casc_pf, first_n);
        if (!verify_word_or_parity(G, ls.R10, ls.nR10_final)) return 2;

        Shared sh = {n_max, G, ls.R10, ls.nR10_final, q_casc, first_n, 1, 0, 0, 25, now_sec()};
        pthread_t ths[MAX_THREADS];
        WorkerArg wa[MAX_THREADS];
        memset(wa, 0, sizeof(wa));
        for (int t = 0; t < g_num_threads; t++) {
            wa[t].sh = &sh;
            pthread_create(&ths[t], NULL, sieve_worker, &wa[t]);
        }
        for (int t = 0; t < g_num_threads; t++) pthread_join(ths[t], NULL);
        double sieve_wall_s = now_sec() - sh.t_sieve_start;
        double total_wall_s = ls.lift_s + sieve_wall_s;

        uint64_t tot_raw = 0, tot_sq = 0, tot_casc = 0, tot_p = 0, tot_gt64 = 0, tot_unres = 0;
        double tp = 0, ts = 0, tc = 0, tsv = 0;
        SurvRec gtop[TOP_K]; int n_gtop = 0;
        for (int t = 0; t < g_num_threads; t++) {
            tot_raw += wa[t].raw_cands;
            tot_sq += wa[t].squares_skipped;
            tot_casc += wa[t].after_casc;
            tot_p += wa[t].primes_solved;
            tot_gt64 += wa[t].gt64_primes;
            tot_unres += wa[t].unresolved;
            tp += wa[t].t_prep; ts += wa[t].t_sieve; tc += wa[t].t_casc; tsv += wa[t].t_solve;
            for (int i = 0; i < wa[t].n_top; i++) insert_top(gtop, &n_gtop, &wa[t].top[i]);
        }

        /* Write 100% of solved witnesses in standard 7-column TSV */
        FILE *tf = fopen(tsv_out, "w");
        if (!tf) { fprintf(stderr, "Cannot write %s\n", tsv_out); return 3; }
        fprintf(tf, "p\te\ttype\ta\tb\tc\td\n");
        size_t written = 0;
        u128 max_p = 0, min_p = 0;
        char bp[64], ba[64], bb[64], bc[64], bd[64];
        for (int t = 0; t < g_num_threads; t++) {
            for (size_t i = 0; i < wa[t].n_all_wits; i++) {
                const SurvRec *r = &wa[t].all_wits[i];
                if (r->p > max_p) max_p = r->p;
                if (min_p == 0 || r->p < min_p) min_p = r->p;
                fprintf(tf, "%s\t%d\t%s\t%s\t%s\t%s\t%s\n",
                        u128_to_str(r->p, bp), r->min_e, (r->type == 1) ? "I" : "II",
                        u128_to_str(r->w.a, ba), u128_to_str(r->w.b, bb),
                        u128_to_str(r->w.c, bc), u128_to_str(r->w.d, bd));
                written++;
            }
            free(wa[t].all_wits);
        }
        fclose(tf);

        double eff_rate_sieve = ((double)n_max * frac) / sieve_wall_s;
        double eff_rate_total = ((double)n_max * frac) / total_wall_s;
        double eta_full_sieve_h = (sieve_wall_s / frac) / 3600.0;
        double eta_full_total_h = (total_wall_s / frac) / 3600.0;
        double tsum = tp + ts + tc + tsv; if (tsum <= 0) tsum = 1.0;

        printf("  Lift time=%.3fs | Sieve time=%.3fs | Total=%.3fs (slice %.4f%%)\n",
               ls.lift_s, sieve_wall_s, total_wall_s, 100.0 * frac);
        printf("  Throughput: sieve=%.3e ints/s | lift+sieve=%.3e ints/s\n",
               eff_rate_sieve, eff_rate_total);
        printf("  Full %s ETA: sieve=%.2fh (%.2fd) | lift+sieve=%.2fh (%.2fd)\n",
               bnmax, eta_full_sieve_h, eta_full_sieve_h / 24.0,
               eta_full_total_h, eta_full_total_h / 24.0);
        printf("  Counts: raw=%llu sq=%llu casc=%llu primes=%llu (gt2^64=%llu) unres=%llu\n",
               (unsigned long long)tot_raw, (unsigned long long)tot_sq,
               (unsigned long long)tot_casc, (unsigned long long)tot_p,
               (unsigned long long)tot_gt64, (unsigned long long)tot_unres);
        printf("  Breakdown: prep=%.1f%% | word-OR=%.1f%% | cascade=%.1f%% | MR+solve=%.1f%%\n",
               100.0 * tp / tsum, 100.0 * ts / tsum, 100.0 * tc / tsum, 100.0 * tsv / tsum);
        printf("  Dumped %zu witnesses -> %s (max_p=%s)\n", written, tsv_out, u128_to_str(max_p, bp));

        FILE *jf = fopen(json_out, "w");
        if (!jf) { fprintf(stderr, "Cannot write %s\n", json_out); return 3; }
        fprintf(jf, "{\n");
        fprintf(jf, "  \"n_max\": \"%s\",\n", bnmax);
        const char *wbase = strrchr(wpath, '/');
        const char *wbase2 = strrchr(wpath, '\\');
        if (wbase2 && (!wbase || wbase2 > wbase)) wbase = wbase2;
        wbase = wbase ? (wbase + 1) : wpath;
        fprintf(jf, "  \"wheel_base\": \"%s\",\n", wbase);
        fprintf(jf, "  \"G_9\": %llu, \"G_10\": %llu, \"m9\": %u, \"m10\": %u,\n",
                (unsigned long long)ls.G9, (unsigned long long)ls.G10, ls.m9, ls.m10);
        fprintf(jf, "  \"base_slice\": [%d, %d], \"nR9_total\": %d, \"slice_frac\": %.8f,\n",
                ls.b_start, ls.b_end, ls.nR9_total, frac);
        fprintf(jf, "  \"max_kill_d\": %llu, \"slice_R10_final\": %zu,\n",
                (unsigned long long)max_kill_d, ls.nR10_final);
        fprintf(jf, "  \"threads\": %d,\n", g_num_threads);
        fprintf(jf, "  \"n_sieve\": %d, \"first_n\": %d, \"q_pool\": %u, \"q_cascade\": %u,\n",
                n_sieve, first_n, q_pool, q_casc);
        fprintf(jf, "  \"lift_wall_s\": %.4f, \"sieve_wall_s\": %.4f, \"total_wall_s\": %.4f,\n",
                ls.lift_s, sieve_wall_s, total_wall_s);
        fprintf(jf, "  \"sieve_ints_per_s\": %.6e, \"total_ints_per_s\": %.6e,\n",
                eff_rate_sieve, eff_rate_total);
        fprintf(jf, "  \"full_eta_sieve_h\": %.2f, \"full_eta_total_h\": %.2f,\n",
                eta_full_sieve_h, eta_full_total_h);
        fprintf(jf, "  \"raw_cands\": %llu, \"squares_skipped\": %llu, \"after_cascade\": %llu,\n",
                (unsigned long long)tot_raw, (unsigned long long)tot_sq, (unsigned long long)tot_casc);
        fprintf(jf, "  \"primes_solved\": %llu, \"primes_gt_u64\": %llu, \"unresolved\": %llu,\n",
                (unsigned long long)tot_p, (unsigned long long)tot_gt64, (unsigned long long)tot_unres);
        fprintf(jf, "  \"min_p\": \"%s\", \"max_p\": \"%s\",\n",
                u128_to_str(min_p, ba), u128_to_str(max_p, bb));
        fprintf(jf, "  \"witnesses_dumped\": %zu,\n", written);
        fprintf(jf, "  \"time_pct\": {\"prep\": %.2f, \"word_or\": %.2f, \"cascade\": %.2f, \"mr_solve\": %.2f},\n",
                100.0 * tp / tsum, 100.0 * ts / tsum, 100.0 * tc / tsum, 100.0 * tsv / tsum);
        fprintf(jf, "  \"top_survivors\": [\n");
        for (int i = 0; i < n_gtop; i++) {
            const SurvRec *r = &gtop[i];
            fprintf(jf,
                    "    {\"p\": \"%s\", \"min_e\": %d, \"type\": \"%s\", \"a\": \"%s\", \"b\": \"%s\", \"c\": \"%s\", \"d\": \"%s\"}%s\n",
                    u128_to_str(r->p, bp), r->min_e, (r->type == 1) ? "I" : "II",
                    u128_to_str(r->w.a, ba), u128_to_str(r->w.b, bb),
                    u128_to_str(r->w.c, bc), u128_to_str(r->w.d, bd),
                    (i + 1 < n_gtop) ? "," : "");
        }
        fprintf(jf, "  ]\n}\n");
        fclose(jf);
        free(ls.R10);
        return (tot_unres == 0) ? 0 : 1;
    }

    fprintf(stderr, "Usage:\n  %s --lift-stats <wheel_G9> <m10> <b0> <b1> <max_kill_d> <json>\n"
                    "  %s --run <N_max> <wheel_G9> <m10> <max_kill_d> <n_sieve> <first_n> <q_pool> <q_casc> <b0> <b1> <json> <tsv> [threads]\n",
            argv[0], argv[0]);
    return 1;
}
