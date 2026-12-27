/* Stage 13A: Complete Salez (2014) 7-Equation + G_7 CRT Wheel C Sieve.
 *
 * Upgrades over Stage 12B:
 *   - Fast O(log^2 F) Tonelli-Shanks + Hensel + CRT modsqrt_all() (verified vs brute force!)
 *   - Extends CRT wheel to G_7 = 24*5*7*11*13*17*19*23 = 892,371,480
 *     (|R_7| = 147,348 surviving residues, mean_gap g_7 = 6,056.2 — 43.3x sparser than Mordell-840!)
 *   - Handles composite killing divisors d up to 37,182,145 with 128-bit overflow safety
 *   - Atomic 20% progress milestones for 10^15 / 10^16 runs
 *   - Pure native uint64_t / __uint128_t (safe up to > 10^18, zero GMP penalty!)
 *
 * Usage:
 *   stage13_salez7_g7.exe [N_max] [wheel_level: 5|6|7] [q_sieve] [q_cascade] [json_out]
 */

#include "es_compat.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

#define NUM_THREADS 16
#define MAX_FILTER_Q 4096
#define CHUNK_K 131072ULL
#define CHUNK_WORDS (CHUNK_K / 64ULL)
#define E_MAX 4000
#define MAX_DIVS 16384
#define TOP_K 20

static uint64_t g_primes_list[1024];
static int g_nprimes = 0;
static uint8_t g_is_comp[MAX_FILTER_Q + 1];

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

/* ---------- Fast Tonelli-Shanks + Hensel + CRT modsqrt_all ---------- */

static uint64_t tonelli_shanks(uint64_t n, uint64_t p) {
    n %= p;
    if (n == 0) return 0;
    if (p == 2) return n;
    if (powmod64(n, (p - 1) / 2, p) != 1) return UINT64_MAX; /* no root */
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
        m = i;
        c = mulmod64(b, b, p);
        t = mulmod64(t, c, p);
        r = mulmod64(r, b, p);
    }
    return r;
}

/* Roots of x^2 = s (mod p^e) for odd prime p */
static int modsqrt_odd_prime_pow(uint64_t s, uint64_t p, int e, uint64_t *out) {
    uint64_t pe = 1;
    for (int i = 0; i < e; i++) pe *= p;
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
    uint64_t r0 = tonelli_shanks(t, p);
    if (r0 == UINT64_MAX) return 0;
    int lift_e = e - v;
    uint64_t mod = p;
    uint64_t r = r0;
    for (int cur = 1; cur < lift_e; cur++) {
        uint64_t nmod = mod * p;
        uint64_t diff = (t % nmod + nmod - mulmod64(r, r, nmod)) % nmod;
        uint64_t q = (diff / mod) % p;
        uint64_t inv2r = modinv_u64((2 * r) % p, p);
        uint64_t k = (q * inv2r) % p;
        r = (r + k * mod) % nmod;
        mod = nmod;
    }
    uint64_t scale = 1; for (int i = 0; i < v / 2; i++) scale *= p;
    uint64_t step = mod;
    int cnt = 0;
    uint64_t base1 = mulmod64(r, scale, pe);
    uint64_t base2 = (pe - base1) % pe;
    for (uint64_t m_off = 0; m_off < pe / scale && cnt < 256; m_off += step) {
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
    Fac facs[32];
    int nf = factor64(n, facs);
    uint64_t cur[512], nxt[512], pr[256];
    cur[0] = 0; int ncur = 1; uint64_t cmod = 1;
    for (int i = 0; i < nf; i++) {
        uint64_t p = facs[i].p; int e = facs[i].e;
        if (p == 2) { *cnt = 0; return; } /* Salez F is always odd */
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

static int test_modsqrt(void) {
    static const uint64_t ns[] = {15, 21, 35, 55, 77, 105, 1155};
    uint64_t out[512]; int cnt = 0;
    for (int ni = 0; ni < 7; ni++) {
        uint64_t n = ns[ni];
        for (uint64_t s = 0; s < (n < 50 ? n : 50); s++) {
            modsqrt_all(s, n, out, &cnt, 512);
            /* Verify each returned root */
            for (int i = 0; i < cnt; i++) {
                if (mulmod64(out[i], out[i], n) != s % n) {
                    fprintf(stderr, "MODSQRT BAD ROOT n=%llu s=%llu x=%llu\n",
                            (unsigned long long)n, (unsigned long long)s, (unsigned long long)out[i]);
                    return 0;
                }
            }
            /* Count brute force */
            int bf = 0;
            for (uint64_t x = 0; x < n; x++) if (mulmod64(x, x, n) == s % n) bf++;
            if (cnt != bf) {
                fprintf(stderr, "MODSQRT COUNT FAIL n=%llu s=%llu got=%d bf=%d\n",
                        (unsigned long long)n, (unsigned long long)s, cnt, bf);
                return 0;
            }
        }
    }
    printf("  Tonelli-Shanks + Hensel + CRT modsqrt self-test: PASSED!\n");
    return 1;
}

/* ---------- Salez (2014) Complete 7-Equation Filter Generator ---------- */

static void build_salez7_filter(uint32_t m, uint8_t *S) {
    memset(S, 0, m);
    S[0] = 1;
    uint64_t *D1 = (uint64_t *)malloc(MAX_DIVS * sizeof(uint64_t));
    uint64_t *D2 = (uint64_t *)malloc(MAX_DIVS * sizeof(uint64_t));
    uint64_t Q[512];
    const uint32_t T[4] = {1, 2, 3, 6};
    uint32_t u = (uint32_t)gcd64(m, 3);

    /* filter1a: B + pC = 0 mod (4BCD - 1) */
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
                    S[(m - (r % m)) % m] = 1;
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

        /* filter1b & filter2a */
        for (int j = 0; j < nd1; j++) {
            uint64_t a = D1[j], b = m1 / a;
            if (b < a || gcd64(a, b) > 1) continue;
            int nd2 = get_divisors(a + b, D2);
            for (int k = 0; k < nd2; k++) {
                uint64_t E = D2[k];
                if ((E + 1) % v != 0) continue;
                S[(m - (E % m)) % m] = 1;
                uint64_t invE = modinv_u64(E % m, m);
                if (invE > 0) S[(m - invE) % m] = 1;
            }
        }

        /* filter1c: p + E + 4B^2D = 0 mod 4BDE */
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
                S[(m - (uint32_t)(s128 % m)) % m] = 1;
            }
        }

        /* filter2b: p + F = 0 mod 4BC, pB + C = 0 mod F */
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
                S[(m - (s % m)) % m] = 1;
            }
        }

        /* filter2c: p + F = 0 mod 4BD, 4B^2D + 1 = 0 mod F (128-bit guarded) */
        for (int j = 0; j < nd1; j++) {
            uint64_t b = D1[j];
            __uint128_t val128 = (__uint128_t)4 * b * m1 + 1;
            if (val128 >= (((__uint128_t)1) << 63)) continue;
            uint64_t val = (uint64_t)val128;
            int nd2 = get_divisors(val, D2);
            for (int k = 0; k < nd2; k++) {
                uint64_t F = D2[k];
                if ((F + 1) % v != 0) continue;
                S[(m - (F % m)) % m] = 1;
            }
        }

        /* filter2d: p + F = 0 mod 4CD, p^2 + 4C^2D = 0 mod F */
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
                    uint64_t q = Q[ni];
                    uint64_t m4cd = 4ULL * cd;
                    uint64_t r1 = (m4cd - (F % m4cd)) % m4cd;
                    uint64_t s = chrem2(q, F, r1, m4cd);
                    if ((s - 1) % v != 0) continue;
                    S[s % m] = 1;
                }
            }
        }
    }
    free(D1); free(D2);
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
        if (got != pub[i].cnt) {
            fprintf(stderr, "PARITY FAIL S_%u: got %d expected %d\n", m, got, pub[i].cnt);
            return 0;
        }
        for (int j = 0; j < pub[i].cnt; j++) {
            if (!buf[pub[i].vals[j]]) { fprintf(stderr, "PARITY FAIL S_%u missing %u\n", m, pub[i].vals[j]); return 0; }
        }
    }
    printf("  Published Salez S_5..S_37 parity check: 10/10 EXACT MATCH!\n");
    return 1;
}

/* ---------- Witness Solver & Self-Test ---------- */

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

static int verify_prime_witness_selftest(uint8_t *prime_filters[]) {
    int checked = 0;
    for (int pi = 2; pi < g_nprimes && g_primes_list[pi] <= 199; pi++) {
        uint32_t q = (uint32_t)g_primes_list[pi];
        uint8_t *S = prime_filters[pi];
        for (uint32_t r = 1; r < q; r++) {
            if (!S[r]) continue;
            uint64_t p = chrem2(1, 24, r, q);
            while (p < 25 || !is_prime64(p)) p += 24ULL * q;
            Witness w; int ok = 0;
            for (int e = 3; e <= E_MAX; e += 4) {
                if (find_pair_mod_e((p + e) / 4ULL, e, &w) &&
                    (__uint128_t)4 * w.a * w.b * w.d == (__uint128_t)p + e && (w.a + w.b) % e == 0) { ok = 1; break; }
                if (find_pair_mod_e((uint64_t)(((__uint128_t)p * e + 1) / 4ULL), e, &w) &&
                    (__uint128_t)4 * w.a * w.b * w.d == (__uint128_t)p * e + 1 && (w.a + w.b) % e == 0) { ok = 1; break; }
            }
            if (!ok) { fprintf(stderr, "WITNESS SELF-TEST FAIL q=%u r=%u\n", q, r); return 0; }
            checked++;
        }
    }
    printf("  128-bit witness self-test PASSED: %d/%d prime filter residues (q<=199)!\n", checked, checked);
    return 1;
}

/* ---------- CRT Wheel Builder (G_5 / G_6 / G_7) ---------- */

static uint64_t build_crt_wheel(int level, uint64_t **out_R, int *out_nR) {
    static const uint32_t wp[7] = {5, 7, 11, 13, 17, 19, 23};
    uint64_t G = 24ULL;
    uint64_t *R = (uint64_t *)malloc(sizeof(uint64_t));
    R[0] = 1; int nR = 1;

    uint8_t *pf[7];
    for (int i = 0; i < level; i++) {
        pf[i] = (uint8_t *)malloc(wp[i]);
        build_salez7_filter(wp[i], pf[i]);
    }

    for (int li = 0; li < level; li++) {
        uint32_t m = wp[li];
        uint64_t newG = G * m;
        int ncap = nR * (int)m;
        uint64_t *R2 = (uint64_t *)malloc((size_t)ncap * sizeof(uint64_t));
        int nR2 = 0;
        for (int i = 0; i < nR; i++) {
            for (uint32_t a = 0; a < m; a++) {
                if (pf[li][a]) continue;
                R2[nR2++] = chrem2(R[i], G, a, m);
            }
        }
        free(R);
        uint64_t prod = newG / 24ULL;
        uint64_t divs[256];
        int nd = get_divisors(prod, divs);
        uint8_t *alive = (uint8_t *)malloc((size_t)nR2);
        memset(alive, 1, (size_t)nR2);
        for (int di = 0; di < nd; di++) {
            uint32_t d = (uint32_t)divs[di];
            if (d <= m || d % m != 0) continue;
            uint8_t *Sd = (uint8_t *)malloc((size_t)d);
            if (!Sd) { fprintf(stderr, "OOM Sd d=%u\n", d); exit(1); }
            build_salez7_filter(d, Sd);
            for (int j = 0; j < nR2; j++) {
                if (alive[j] && Sd[R2[j] % d]) alive[j] = 0;
            }
            free(Sd);
        }
        R = (uint64_t *)malloc((size_t)nR2 * sizeof(uint64_t));
        nR = 0;
        for (int j = 0; j < nR2; j++) if (alive[j]) R[nR++] = R2[j];
        free(R2); free(alive);
        G = newG;
        printf("  Wheel level %d (m=%2u): G=%11llu  |R|=%6d  mean_gap=%.1f\n",
               li + 1, m, (unsigned long long)G, nR, (double)G / nR);
        fflush(stdout);
    }
    for (int i = 0; i < level; i++) free(pf[i]);
    *out_R = R; *out_nR = nR;
    return G;
}

/* ---------- Sieve Filter Structures & Worker ---------- */

typedef struct {
    uint32_t q;
    uint32_t invG;
    uint8_t *S;
    uint32_t *rems;
    int n_rems;
    double density;
} PrimeFilter;

static PrimeFilter *g_sieve_pf = NULL;
static int g_n_sieve_pf = 0;
static PrimeFilter *g_casc_pf = NULL;
static int g_n_casc_pf = 0;

static int cmp_pf_desc(const void *a, const void *b) {
    const PrimeFilter *x = (const PrimeFilter *)a, *y = (const PrimeFilter *)b;
    return (y->density > x->density) - (y->density < x->density);
}

typedef struct { uint64_t p; int min_e; int type; Witness w; } SurvRec;

typedef struct {
    uint64_t n_max;
    uint64_t G;
    uint64_t *R;
    int nR;
    int q_cascade;
    int next_ri;
    int done_ri;
    int next_pct;
    double t_sieve_start;
    SurvRec top[TOP_K];
    int n_top;
} Shared;

static inline double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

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
    uint64_t raw_cands, after_casc, primes_solved, unresolved;
    double t_sieve, t_casc, t_solve;
    SurvRec top[TOP_K];
    int n_top;
} WorkerArg;

static void *sieve_worker(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    Shared *sh = wa->sh;
    uint64_t G = sh->G, n_max = sh->n_max;
    uint64_t *bits = (uint64_t *)es_aligned_malloc(CHUNK_WORDS * sizeof(uint64_t), 64);
    int total_rems = 0;
    for (int i = 0; i < g_n_sieve_pf; i++) total_rems += g_sieve_pf[i].n_rems;
    uint64_t *offs = (uint64_t *)malloc((size_t)(total_rems + 1) * sizeof(uint64_t));

    for (;;) {
        int ri = __atomic_fetch_add(&sh->next_ri, 1, __ATOMIC_RELAXED);
        if (ri >= sh->nR) break;
        uint64_t r0 = sh->R[ri];
        if (r0 <= n_max) {
            uint64_t total_k = (n_max - r0) / G + 1ULL;
            int idx = 0;
            for (int fi = 0; fi < g_n_sieve_pf; fi++) {
                const PrimeFilter *pf = &g_sieve_pf[fi];
                uint32_t q = pf->q, invG = pf->invG;
                uint32_t r0m = (uint32_t)(r0 % q);
                for (int j = 0; j < pf->n_rems; j++) {
                    uint32_t rem = pf->rems[j];
                    uint32_t diff = (rem + q - r0m) % q;
                    uint64_t off = ((uint64_t)diff * invG) % q;
                    if (rem == 0 && r0 + off * G == q) off += q;
                    offs[idx++] = off;
                }
            }

            for (uint64_t k0 = 0; k0 < total_k; k0 += CHUNK_K) {
                uint64_t k_len = (k0 + CHUNK_K <= total_k) ? CHUNK_K : (total_k - k0);
                uint64_t n_words = (k_len + 63ULL) >> 6;
                double t0 = now_sec();
                memset(bits, 0, (size_t)n_words * sizeof(uint64_t));
                if (k0 == 0 && r0 <= 23) bits[0] |= 1ULL;

                idx = 0;
                for (int fi = 0; fi < g_n_sieve_pf; fi++) {
                    uint32_t q = g_sieve_pf[fi].q;
                    int nr = g_sieve_pf[fi].n_rems;
                    for (int j = 0; j < nr; j++) {
                        uint64_t pos = offs[idx];
                        for (; pos < k_len; pos += q) bits[pos >> 6] |= (1ULL << (pos & 63));
                        offs[idx++] = pos - k_len;
                    }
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
                        if (n <= 23 || n > n_max) continue;
                        wa->raw_cands++;

                        double tc0 = now_sec();
                        int trapped = 0;
                        for (int ci = 0; ci < g_n_casc_pf; ci++) {
                            uint32_t q = g_casc_pf[ci].q;
                            uint32_t rm = (uint32_t)(n % q);
                            if (g_casc_pf[ci].S[rm]) {
                                if (rm == 0 && n == q) continue;
                                trapped = 1; break;
                            }
                        }
                        double tc1 = now_sec();
                        wa->t_casc += tc1 - tc0;
                        if (trapped) continue;
                        wa->after_casc++;

                        double ts0 = now_sec();
                        if (!is_prime64(n)) { wa->t_solve += now_sec() - ts0; continue; }
                        wa->primes_solved++;
                        Witness wit = {0}; int found = 0, wtype = 0;
                        for (int e = 3; e <= E_MAX; e += 4) {
                            uint64_t Ke = (n + (uint64_t)e) / 4ULL;
                            if (find_pair_mod_e(Ke, e, &wit)) { found = 1; wtype = 2; break; }
                            uint64_t Me = (uint64_t)(((__uint128_t)n * (uint64_t)e + 1ULL) / 4ULL);
                            if (find_pair_mod_e(Me, e, &wit)) { found = 1; wtype = 1; break; }
                        }
                        wa->t_solve += now_sec() - ts0;
                        if (!found) {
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
        if (sh->nR >= 10000 && n_max >= 100000000000000ULL) {
            int pct = (int)(((int64_t)done * 100) / sh->nR);
            int nxt = __atomic_load_n(&sh->next_pct, __ATOMIC_RELAXED);
            if (pct >= nxt && __atomic_compare_exchange_n(&sh->next_pct, &nxt, nxt + 20, 0,
                                                          __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
                double dt = now_sec() - sh->t_sieve_start;
                double eff_n = (double)n_max * ((double)done / (double)sh->nR);
                printf("  [progress %3d%%] elapsed=%.2fs  rate=%.2e ints/s\n", pct, dt, eff_n / (dt > 1e-9 ? dt : 1e-9));
                fflush(stdout);
            }
        }
    }
    es_aligned_free(bits); free(offs);
    return NULL;
}

int main(int argc, char **argv) {
    init_primes();
    if (!test_modsqrt()) return 1;
    if (!verify_published_filters()) return 1;

    uint64_t n_max = (argc >= 2) ? strtoull(argv[1], NULL, 10) : 100000000000000ULL;
    int wheel_level = (argc >= 3) ? atoi(argv[2]) : 7;
    uint32_t q_sieve = (argc >= 4) ? (uint32_t)strtoul(argv[3], NULL, 10) : 180U;
    uint32_t q_casc  = (argc >= 5) ? (uint32_t)strtoul(argv[4], NULL, 10) : 3000U;
    const char *json_out = (argc >= 6) ? argv[5] : "stage13_g7_sieve.json";

    printf("==========================================================================\n");
    printf("STAGE 13A: SALEZ-7 COMPLETE + G_%d CRT WHEEL SIEVE (16T) <= %llu\n",
           wheel_level, (unsigned long long)n_max);
    printf("  q_sieve=%u | q_cascade=%u\n", q_sieve, q_casc);
    printf("==========================================================================\n");
    fflush(stdout);

    double t_start = now_sec();
    uint8_t *all_S[1024];
    int all_cnt[1024];
    for (int pi = 2; pi < g_nprimes && g_primes_list[pi] <= q_casc; pi++) {
        uint32_t q = (uint32_t)g_primes_list[pi];
        all_S[pi] = (uint8_t *)malloc(q);
        build_salez7_filter(q, all_S[pi]);
        int c = 0; for (uint32_t r = 0; r < q; r++) c += all_S[pi][r];
        all_cnt[pi] = c;
    }
    if (!verify_prime_witness_selftest(all_S)) return 1;

    uint64_t *R = NULL; int nR = 0;
    uint64_t G = build_crt_wheel(wheel_level, &R, &nR);
    if (wheel_level == 5 && nR != 1507) { fprintf(stderr, "WHEEL MISMATCH R_5=%d\n", nR); return 1; }
    if (wheel_level == 6 && nR != 13380) { fprintf(stderr, "WHEEL MISMATCH R_6=%d\n", nR); return 1; }
    if (wheel_level == 7 && nR != 147348) { fprintf(stderr, "WHEEL MISMATCH R_7=%d\n", nR); return 1; }

    uint32_t max_wp = (wheel_level == 5) ? 17U : ((wheel_level == 6) ? 19U : 23U);
    g_sieve_pf = (PrimeFilter *)malloc(1024 * sizeof(PrimeFilter));
    g_casc_pf  = (PrimeFilter *)malloc(1024 * sizeof(PrimeFilter));
    g_n_sieve_pf = 0; g_n_casc_pf = 0;
    for (int pi = 2; pi < g_nprimes && g_primes_list[pi] <= q_casc; pi++) {
        uint32_t q = (uint32_t)g_primes_list[pi];
        if (q <= max_wp) continue;
        PrimeFilter pf;
        pf.q = q;
        pf.invG = (uint32_t)modinv_u64(G % q, q);
        pf.S = all_S[pi];
        pf.n_rems = all_cnt[pi];
        pf.density = (double)all_cnt[pi] / (double)q;
        pf.rems = (uint32_t *)malloc((size_t)pf.n_rems * sizeof(uint32_t));
        int k = 0; for (uint32_t r = 0; r < q; r++) if (pf.S[r]) pf.rems[k++] = r;
        if (q <= q_sieve) g_sieve_pf[g_n_sieve_pf++] = pf;
        else g_casc_pf[g_n_casc_pf++] = pf;
    }
    qsort(g_sieve_pf, (size_t)g_n_sieve_pf, sizeof(PrimeFilter), cmp_pf_desc);
    qsort(g_casc_pf,  (size_t)g_n_casc_pf,  sizeof(PrimeFilter), cmp_pf_desc);
    printf("  Active prime filters: sieve=%d (q<=%u), cascade=%d (%u<q<=%u)\n",
           g_n_sieve_pf, q_sieve, g_n_casc_pf, q_sieve, q_casc);
    fflush(stdout);

    double t_sieve_start = now_sec();
    Shared sh; memset(&sh, 0, sizeof(sh));
    sh.n_max = n_max; sh.G = G; sh.R = R; sh.nR = nR; sh.q_cascade = (int)q_casc;
    sh.next_pct = 20; sh.t_sieve_start = t_sieve_start;

    WorkerArg wa[NUM_THREADS]; memset(wa, 0, sizeof(wa));
    pthread_t th[NUM_THREADS];
    for (int i = 0; i < NUM_THREADS; i++) {
        wa[i].sh = &sh;
        pthread_create(&th[i], NULL, sieve_worker, &wa[i]);
    }
    for (int i = 0; i < NUM_THREADS; i++) pthread_join(th[i], NULL);

    uint64_t raw = 0, ac = 0, ps = 0, unr = 0;
    double ts = 0, tc = 0, tsv = 0;
    SurvRec gtop[TOP_K]; int ng = 0;
    for (int i = 0; i < NUM_THREADS; i++) {
        raw += wa[i].raw_cands; ac += wa[i].after_casc; ps += wa[i].primes_solved; unr += wa[i].unresolved;
        ts += wa[i].t_sieve; tc += wa[i].t_casc; tsv += wa[i].t_solve;
        for (int j = 0; j < wa[i].n_top; j++) insert_top(gtop, &ng, &wa[i].top[j]);
    }
    double t_end = now_sec();
    double dt_sieve = t_end - t_sieve_start;
    double dt_total = t_end - t_start;
    double dt_sum = ts + tc + tsv; if (dt_sum < 1e-9) dt_sum = 1.0;

    printf("  Precompute+Wheel time  : %.3f s\n", t_sieve_start - t_start);
    printf("  Sieve+Verify wall time : %.3f s (%.2e ints/s)\n", dt_sieve, (double)n_max / dt_sieve);
    printf("  Projections            : 10^15=%.2f min | 10^16=%.1f min | 10^17=%.2f h | 10^18=%.2f d\n",
           (dt_sieve * (1e15 / (double)n_max)) / 60.0,
           (dt_sieve * (1e16 / (double)n_max)) / 60.0,
           (dt_sieve * (1e17 / (double)n_max)) / 3600.0,
           (dt_sieve * (1e18 / (double)n_max)) / 86400.0);
    printf("  Raw bitset survivors   : %llu -> after cascade: %llu -> primes solved: %llu -> unresolved: %llu\n",
           (unsigned long long)raw, (unsigned long long)ac, (unsigned long long)ps, (unsigned long long)unr);
    printf("  Thread-time breakdown  : sieve=%.1f%% | cascade=%.1f%% | MR+solve=%.1f%%\n",
           100.0 * ts / dt_sum, 100.0 * tc / dt_sum, 100.0 * tsv / dt_sum);

    FILE *fp = fopen(json_out, "w");
    if (fp) {
        fprintf(fp, "{\n");
        fprintf(fp, "  \"n_max\": %llu,\n  \"wheel_level\": %d,\n  \"G\": %llu,\n  \"n_R\": %d,\n",
                (unsigned long long)n_max, wheel_level, (unsigned long long)G, nR);
        fprintf(fp, "  \"q_sieve\": %u,\n  \"q_cascade\": %u,\n", q_sieve, q_casc);
        fprintf(fp, "  \"raw_cands\": %llu,\n  \"after_cascade\": %llu,\n  \"primes_solved\": %llu,\n  \"unresolved\": %llu,\n",
                (unsigned long long)raw, (unsigned long long)ac, (unsigned long long)ps, (unsigned long long)unr);
        fprintf(fp, "  \"precompute_s\": %.4f,\n  \"sieve_wall_s\": %.4f,\n  \"total_s\": %.4f,\n",
                t_sieve_start - t_start, dt_sieve, dt_total);
        fprintf(fp, "  \"ints_per_s\": %.2f,\n", (double)n_max / dt_sieve);
        fprintf(fp, "  \"proj_1e16_min\": %.2f,\n  \"proj_1e17_h\": %.2f,\n  \"proj_1e18_d\": %.2f,\n",
                (dt_sieve * (1e16 / (double)n_max)) / 60.0,
                (dt_sieve * (1e17 / (double)n_max)) / 3600.0,
                (dt_sieve * (1e18 / (double)n_max)) / 86400.0);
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
