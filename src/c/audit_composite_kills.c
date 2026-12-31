/* Phase 1 (Item 1): Instrument build_salez7_filter_cb verbatim from build_g9_wheel.c
 * to emit exact generating tuples (d, rem, eq_id, t, p1, p2, p3, p4) for composite divisors d
 * of G_9(47)/24 and G_9(31)/24 so independent Python/gmpy2 can verify EVERY killed class.
 *
 * Also supports --diff-wheel mode to verify exact composite-kill count between lifted G_8(29)
 * and wheel_G9_47.bin, and sample killed residues to confirm every one is hit by a composite d.
 */

#include "es_compat.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define WHEEL_MAGIC 0x4553573847380001ULL
#define MAX_FILTER_Q 32768
#define MAX_DIVS 65536

static uint64_t g_primes_list[4096];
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
                if (nd >= MAX_DIVS) {
                    fprintf(stderr, "FATAL: divisor overflow for n=%llu (MAX_DIVS=%d)\n",
                            (unsigned long long)n, MAX_DIVS);
                    exit(1);
                }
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
        for (uint64_t x = 0; x < pe; x += step) {
            if (cnt >= 2048) {
                fprintf(stderr, "FATAL: modsqrt_odd_prime_pow overflow (sp=0, p=%llu, e=%d)\n",
                        (unsigned long long)p, e);
                exit(1);
            }
            out[cnt++] = x;
        }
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
    for (uint64_t m_off = 0; m_off < pe / scale; m_off += mod) {
        uint64_t x1 = (base1 + m_off * scale) % pe;
        uint64_t x2 = (base2 + m_off * scale) % pe;
        if (cnt >= 2048) {
            fprintf(stderr, "FATAL: modsqrt_odd_prime_pow overflow (p=%llu, e=%d)\n",
                    (unsigned long long)p, e);
            exit(1);
        }
        out[cnt++] = x1;
        if (x2 != x1) {
            if (cnt >= 2048) {
                fprintf(stderr, "FATAL: modsqrt_odd_prime_pow overflow (p=%llu, e=%d)\n",
                        (unsigned long long)p, e);
                exit(1);
            }
            out[cnt++] = x2;
        }
    }
    return cnt;
}
static void modsqrt_all(uint64_t s, uint64_t n, uint64_t *out, int *cnt, int max_out) {
    *cnt = 0;
    if (n <= 1) { if (n == 1) { out[0] = 0; *cnt = 1; } return; }
    s %= n;
    Fac facs[32]; int nf = factor64(n, facs);
    static uint64_t cur[4096], nxt[4096], pr[2048];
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
                if (nnxt >= max_out || nnxt >= 4096) {
                    fprintf(stderr, "FATAL: modsqrt_all overflow for n=%llu (max_out=%d)\n",
                            (unsigned long long)n, max_out);
                    exit(1);
                }
                nxt[nnxt++] = (cmod == 1) ? pr[b] : chrem2(cur[a], cmod, pr[b], pe);
            }
        }
        memcpy(cur, nxt, (size_t)nnxt * sizeof(uint64_t));
        ncur = nnxt; cmod *= pe;
    }
    memcpy(out, cur, (size_t)ncur * sizeof(uint64_t));
    *cnt = ncur;
}

typedef struct {
    FILE *out;
    uint32_t m;
    int eq_counts[8]; /* 0=1a, 1=1b, 2=1c, 3=2a, 4=2b, 5=2c, 6=2d */
    int eq_cap;       /* max emitted per equation type per d */
    int unique_only;  /* 1 = emit exactly one cert per unique non-zero killed residue */
    uint8_t *seen;
    int total_unique;
    int total_emitted;
} AuditCtx;

static void emit_cert(AuditCtx *ctx, int eq_idx, const char *eq_name,
                      uint32_t rem, uint32_t t,
                      uint64_t p1, uint64_t p2, uint64_t p3, uint64_t p4) {
    if (rem == 0) return;
    int is_new = !ctx->seen[rem];
    if (is_new) { ctx->seen[rem] = 1; ctx->total_unique++; }
    int should_emit = ctx->unique_only ? is_new : (ctx->eq_counts[eq_idx] < ctx->eq_cap);
    if (should_emit) {
        ctx->eq_counts[eq_idx]++;
        ctx->total_emitted++;
        fprintf(ctx->out, "%u\t%u\t%s\t%u\t%llu\t%llu\t%llu\t%llu\n",
                ctx->m, rem, eq_name, t,
                (unsigned long long)p1, (unsigned long long)p2,
                (unsigned long long)p3, (unsigned long long)p4);
    }
}

/* Verbatim copy of build_salez7_filter_cb with certificate emission */
static int audit_one_d(uint32_t m, FILE *out, int eq_cap, int unique_only, int quiet) {
    AuditCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.out = out; ctx.m = m; ctx.eq_cap = eq_cap; ctx.unique_only = unique_only;
    ctx.seen = (uint8_t *)calloc((size_t)m, 1);
    if (!ctx.seen) { fprintf(stderr, "OOM seen m=%u\n", m); exit(1); }

    uint64_t *D1 = (uint64_t *)malloc(MAX_DIVS * sizeof(uint64_t));
    uint64_t *D2 = (uint64_t *)malloc(MAX_DIVS * sizeof(uint64_t));
    uint64_t *Q  = (uint64_t *)malloc(4096 * sizeof(uint64_t));
    if (!D1 || !D2 || !Q) { fprintf(stderr, "OOM work buffers m=%u\n", m); exit(1); }
    const uint32_t T[4] = {1, 2, 3, 6};
    uint32_t u = (uint32_t)gcd64(m, 3);

    /* (1a): p1=m1, p2=b, p3=c, p4=r */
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
                    uint32_t rem = (uint32_t)((m - (r % m)) % m);
                    emit_cert(&ctx, 0, "1a", rem, 0, m1, b, c, r);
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

        /* (1b) & (2a): p1=a, p2=b, p3=E, p4=m1 */
        for (int j = 0; j < nd1; j++) {
            uint64_t a = D1[j], b = m1 / a;
            if (b < a || gcd64(a, b) > 1) continue;
            int nd2 = get_divisors(a + b, D2);
            for (int k = 0; k < nd2; k++) {
                uint64_t E = D2[k];
                if ((E + 1) % v != 0) continue;
                uint32_t rem1 = (uint32_t)((m - (E % m)) % m);
                emit_cert(&ctx, 1, "1b", rem1, t, a, b, E, m1);
                uint64_t invE = modinv_u64(E % m, m);
                if (invE > 0) {
                    uint32_t rem2 = (uint32_t)((m - invE) % m);
                    emit_cert(&ctx, 3, "2a", rem2, t, a, b, E, m1);
                }
            }
        }
        /* (1c): p1=E, p2=bd, p3=b, p4=m1 */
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
                uint32_t rem = (uint32_t)((m - (uint32_t)(s128 % m)) % m);
                emit_cert(&ctx, 2, "1c", rem, t, E, bd, b, m1);
            }
        }
        /* (2b): p1=F, p2=b, p3=c, p4=s */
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
                uint32_t rem = (uint32_t)((m - (s % m)) % m);
                emit_cert(&ctx, 4, "2b", rem, t, F, b, c, s);
            }
        }
        /* (2c): p1=b, p2=F, p3=m1, p4=0 */
        for (int j = 0; j < nd1; j++) {
            uint64_t b = D1[j];
            __uint128_t val128 = (__uint128_t)4 * b * m1 + 1;
            if (val128 >= (((__uint128_t)1) << 63)) {
                fprintf(stderr, "FATAL: (2c) value exceeds 2^63 for d=%u, b=%llu, m1=%llu\n",
                        m, (unsigned long long)b, (unsigned long long)m1);
                exit(1);
            }
            int nd2 = get_divisors((uint64_t)val128, D2);
            for (int k = 0; k < nd2; k++) {
                uint64_t F = D2[k];
                if ((F + 1) % v != 0) continue;
                uint32_t rem = (uint32_t)((m - (F % m)) % m);
                emit_cert(&ctx, 5, "2c", rem, t, b, F, m1, 0);
            }
        }
        /* (2d): p1=F, p2=c, p3=cd/c, p4=s */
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
                modsqrt_all(s2, F, Q, &nq, 4096);
                for (int ni = 0; ni < nq; ni++) {
                    uint64_t m4cd = 4ULL * cd;
                    uint64_t r1 = (m4cd - (F % m4cd)) % m4cd;
                    uint64_t s = chrem2(Q[ni], F, r1, m4cd);
                    if ((s - 1) % v != 0) continue;
                    uint32_t rem = (uint32_t)(s % m);
                    emit_cert(&ctx, 6, "2d", rem, t, F, c, cd / c, s);
                }
            }
        }
    }
    if (unique_only && ctx.total_emitted != ctx.total_unique) {
        fprintf(stderr, "FATAL: gap in cert emission for d=%u (emitted=%d != unique=%d)\n",
                m, ctx.total_emitted, ctx.total_unique);
        exit(1);
    }
    int emitted = ctx.total_emitted;
    if (!quiet) {
        printf("  d=%8u | unique_nz=%7d | emitted=%7d | [1a:%d 1b:%d 1c:%d 2a:%d 2b:%d 2c:%d 2d:%d]\n",
               m, ctx.total_unique, emitted,
               ctx.eq_counts[0], ctx.eq_counts[1], ctx.eq_counts[2], ctx.eq_counts[3],
               ctx.eq_counts[4], ctx.eq_counts[5], ctx.eq_counts[6]);
        fflush(stdout);
    }
    free(ctx.seen); free(D1); free(D2); free(Q);
    return emitted;
}

static void collect_wheel_divs(uint64_t wheel_prod, uint64_t must_div, uint64_t max_kill_d,
                               uint64_t *targets, int *nt, int max_nt) {
    uint64_t *divs = (uint64_t *)malloc(MAX_DIVS * sizeof(uint64_t));
    if (!divs) { fprintf(stderr, "OOM collecting wheel divs\n"); exit(1); }
    int nd = get_divisors(wheel_prod, divs);
    for (int i = 0; i < nd; i++) {
        uint64_t d = divs[i];
        if (d > must_div && (d % must_div) == 0 && d <= max_kill_d) {
            if (*nt >= max_nt) {
                fprintf(stderr, "FATAL: targets overflow (max_nt=%d)\n", max_nt);
                exit(1);
            }
            targets[(*nt)++] = d;
        }
    }
    free(divs);
}

int main(int argc, char **argv) {
    init_primes();

    if (argc >= 2 && strcmp(argv[1], "--primes-up-to") == 0) {
        if (argc < 3) {
            fprintf(stderr, "Usage: %s --primes-up-to <max_q> [out_tsv]\n", argv[0]);
            return 1;
        }
        uint64_t max_q = (uint64_t)strtoull(argv[2], NULL, 10);
        if (max_q < 5 || max_q > MAX_FILTER_Q) {
            fprintf(stderr, "FATAL: max_q=%llu out of range [5, %d]\n",
                    (unsigned long long)max_q, MAX_FILTER_Q);
            return 1;
        }
        const char *out_path = (argc >= 4) ? argv[3] : "archive_runtime/audit_prime_filters_certs.tsv";
        FILE *out = fopen(out_path, "w");
        if (!out) { fprintf(stderr, "Cannot open %s\n", out_path); return 1; }
        fprintf(out, "d\trem\teq\tt\tp1\tp2\tp3\tp4\n");
        int n_primes_audited = 0;
        int64_t total_certs = 0;
        for (int i = 0; i < g_nprimes; i++) {
            uint64_t q = g_primes_list[i];
            if (q < 5) continue;
            if (q > max_q) break;
            total_certs += audit_one_d((uint32_t)q, out, 0, 1, 0);
            n_primes_audited++;
        }
        fclose(out);
        printf("PRIMES-UP-TO COMPLETE: max_q=%llu | primes=%d | unique_nz_certs=%lld -> %s\n",
               (unsigned long long)max_q, n_primes_audited, (long long)total_certs, out_path);
        return 0;
    }

    if (argc >= 2 && strcmp(argv[1], "--all-wheels") == 0) {
        const char *out_path = (argc >= 3) ? argv[2] : "archive_runtime/audit_all_wheels_certs.tsv";
        uint64_t max_kill_d = (argc >= 4) ? (uint64_t)strtoull(argv[3], NULL, 10) : 1000000ULL;
        const int max_nt = 4096;
        uint64_t *targets = (uint64_t *)malloc((size_t)max_nt * sizeof(uint64_t));
        if (!targets) { fprintf(stderr, "OOM targets\n"); return 1; }
        int nt = 0;

        /* Include ancestor wheel G_8(29)/24 composite divisors (shared by all G_9/G_10 wheels) */
        {
            uint64_t *g8_divs = (uint64_t *)malloc(MAX_DIVS * sizeof(uint64_t));
            if (!g8_divs) { fprintf(stderr, "OOM g8_divs\n"); free(targets); return 1; }
            int nd8 = get_divisors(5ULL*7*11*13*17*19*23*29, g8_divs);
            for (int i = 0; i < nd8; i++) {
                uint64_t d = g8_divs[i];
                if (d > 1 && !is_prime64(d) && d <= max_kill_d) {
                    if (nt >= max_nt) {
                        fprintf(stderr, "FATAL: targets overflow (max_nt=%d)\n", max_nt);
                        exit(1);
                    }
                    targets[nt++] = d;
                }
            }
            free(g8_divs);
        }

        collect_wheel_divs(5ULL*7*11*13*17*19*23*29*47,    47, max_kill_d, targets, &nt, max_nt);
        collect_wheel_divs(5ULL*7*11*13*17*19*23*29*31,    31, max_kill_d, targets, &nt, max_nt);
        collect_wheel_divs(5ULL*7*11*13*17*19*23*29*31*47, 47, max_kill_d, targets, &nt, max_nt);
        collect_wheel_divs(5ULL*7*11*13*17*19*23*29*47*71, 71, max_kill_d, targets, &nt, max_nt);

        qsort(targets, (size_t)nt, sizeof(uint64_t), cmp_u64);
        int nu = 0;
        for (int i = 0; i < nt; i++) {
            if (nu == 0 || targets[i] != targets[nu - 1]) {
                targets[nu++] = targets[i];
            }
        }

        FILE *out = fopen(out_path, "w");
        if (!out) { fprintf(stderr, "Cannot open %s\n", out_path); free(targets); return 1; }
        fprintf(out, "d\trem\teq\tt\tp1\tp2\tp3\tp4\n");
        printf("Auditing ALL %d unique composite divisors (max_kill_d=%llu, 5 wheels incl G_8(29)) -> %s\n",
               nu, (unsigned long long)max_kill_d, out_path);
        int quiet = (nu > 100);
        int64_t total_certs = 0;
        for (int i = 0; i < nu; i++) {
            total_certs += audit_one_d((uint32_t)targets[i], out, 0, 1, quiet);
            if (quiet && ((i + 1) % 200 == 0 || i + 1 == nu)) {
                printf("  progress: %d / %d divisors | total_certs=%lld\n",
                       i + 1, nu, (long long)total_certs);
                fflush(stdout);
            }
        }
        fclose(out);
        free(targets);
        printf("ALL-WHEELS COMPLETE: divisors=%d | unique_nz_certs=%lld -> %s\n",
               nu, (long long)total_certs, out_path);
        return 0;
    }

    const char *out_path = (argc >= 2) ? argv[1] : "audit_composite_certs.tsv";
    int eq_cap = (argc >= 3) ? atoi(argv[2]) : 60;

    /* All 24 small composite divisors <= 10,000 of G_9(47)/24 */
    uint64_t g9_47_prod = 5ULL*7*11*13*17*19*23*29*47;
    uint64_t divs[1024];
    int nd = get_divisors(g9_47_prod, divs);
    uint64_t targets[128];
    int nt = 0;
    for (int i = 0; i < nd; i++) {
        uint64_t d = divs[i];
        if (d > 47 && (d % 47) == 0 && d <= 10000ULL) targets[nt++] = d;
    }
    qsort(targets, (size_t)nt, sizeof(uint64_t), cmp_u64);

    /* Plus 9 medium/large 3-to-6-prime composite divisors of G_9(47)/24 up to 49,930,309 */
    uint64_t extra47[] = {98371, 344839, 1194505, 3703271, 10125727, 13139555, 20559539, 31380349, 49930309};
    for (size_t i = 0; i < sizeof(extra47)/sizeof(extra47[0]); i++) targets[nt++] = extra47[i];

    /* Plus 5 composite divisors of G_9(31)/24 */
    uint64_t extra31[] = {155, 217, 1085, 340535, 32945755};
    for (size_t i = 0; i < sizeof(extra31)/sizeof(extra31[0]); i++) targets[nt++] = extra31[i];

    FILE *out = fopen(out_path, "w");
    if (!out) { fprintf(stderr, "Cannot open %s\n", out_path); return 1; }
    fprintf(out, "d\trem\teq\tt\tp1\tp2\tp3\tp4\n");
    printf("Auditing %d composite divisors (eq_cap=%d per equation per d) -> %s\n", nt, eq_cap, out_path);
    for (int i = 0; i < nt; i++) {
        audit_one_d((uint32_t)targets[i], out, eq_cap, 0, 0);
    }
    fclose(out);
    return 0;
}
