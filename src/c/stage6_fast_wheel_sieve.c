/* Stage 6C: 64-Bit 4-Wheel Word-Parallel C Sieve (-O3 -march=native, 16T).
 *
 * Groups all rules (composite + L1 + L2) with mod in {11,13,17,19,23,29,31,37}
 * into 4 L1-resident uint64_t bit-mask rings per Mordell-840 class ri = 0..5:
 *   Wheel A: 11 * 13 =  143 words (1.1 KB)
 *   Wheel B: 17 * 19 =  323 words (2.6 KB)
 *   Wheel C: 23 * 29 =  667 words (5.3 KB)
 *   Wheel D: 31 * 37 = 1147 words (9.2 KB)
 *
 * For chunk ci == 0, uses exact scalar min_p-checked path (sound for small p).
 * For chunk ci >= 1 (p >= 524,288 * 840 = 4.4e8 >> max min_p), replaces memset
 * and all 11..37 loops with a single tight word-OR loop:
 *   bits[wi] = patA[ia] | patB[ib] | patC[ic] | patD[id];
 * Remaining rules (mod >= 41, FILTER_PRIME_LIMIT = 4000, L2_ES={3,7,11,15,19,23})
 * run via zero-division incremental offsets.
 *
 * Usage: stage6_fast_wheel_sieve.exe [N_max]
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

#define DEFAULT_N_MAX 1000000000000ULL
#define FILTER_PRIME_LIMIT 4000U
#define CHUNK_K 524288ULL
#define CHUNK_WORDS (CHUNK_K / 64ULL)
#define NUM_THREADS 16
#define E_MAX 4000
#define MAX_FACTORS 32
#define MAX_DIVS 65536
#define TOP_K 20

#define PA (11U * 13U)   /*  143 words */
#define PB (17U * 19U)   /*  323 words */
#define PC (23U * 29U)   /*  667 words */
#define PD (31U * 37U)   /* 1147 words */

static const uint32_t MORDELL_840[6] = {1, 121, 169, 289, 361, 529};
static const uint8_t L2_ES[6] = {3, 7, 11, 15, 19, 23};

static uint32_t fprimes[1024];
static int n_fprimes = 0;

typedef struct {
    uint32_t mod;
    uint32_t rem;
    uint64_t min_p;
    uint32_t inv840_m;
    uint8_t  kind;   /* 0=comp, 1=L1 Type II, 2=L2 Type II, 3=L2 Type I */
    uint8_t  e_val;
    uint32_t c, d;
} FilterRule;

static FilterRule *all_rules = NULL;
static int n_all_rules = 0;
static FilterRule *big_rules = NULL;
static int n_big_rules = 0;
static int n_l1_raw = 0, n_l2_raw = 0;

static uint32_t comp_all[32], comp_all_inv[32];
static int n_comp_all = 0;
static uint32_t comp_big[32], comp_big_inv[32];
static int n_comp_big = 0;

/* Precomputed 4-wheel patterns per Mordell-840 residue class ri = 0..5 */
static uint64_t wheelA[6][PA];
static uint64_t wheelB[6][PB];
static uint64_t wheelC[6][PC];
static uint64_t wheelD[6][PD];

static void init_primes(void) {
    uint8_t is_c[FILTER_PRIME_LIMIT + 1];
    memset(is_c, 0, sizeof(is_c));
    for (uint32_t i = 2; i <= FILTER_PRIME_LIMIT; i++) {
        if (!is_c[i]) {
            fprimes[n_fprimes++] = i;
            if (i * i <= FILTER_PRIME_LIMIT) {
                for (uint32_t j = i * i; j <= FILTER_PRIME_LIMIT; j += i) is_c[j] = 1;
            }
        }
    }
}

static inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t mod) {
    return (uint64_t)(((__uint128_t)a * b) % mod);
}

static uint64_t powmod64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1) res = mulmod64(res, base, mod);
        base = mulmod64(base, base, mod);
        exp >>= 1;
    }
    return res;
}

static uint32_t modinv32(uint32_t a, uint32_t p) {
    return (uint32_t)powmod64(a % p, p - 2, p);
}

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) {
        if (n == bases[i]) return 1;
        if (n % bases[i] == 0) return 0;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t a = bases[i];
        if (a >= n) break;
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

static uint64_t pollard_brent(uint64_t n, uint64_t c_seed) {
    if ((n & 1) == 0) return 2;
    uint64_t c = c_seed % (n - 1);
    if (c == 0) c = 1;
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
            g = gcd64(q, n);
            k += lim;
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

typedef struct { uint64_t p; int e; } Factor;

static void factor_rec(uint64_t n, uint64_t *out, int *cnt) {
    if (n <= 1) return;
    if (is_prime64(n)) { out[(*cnt)++] = n; return; }
    uint64_t d = n;
    for (uint64_t c = 1; d == n; c++) d = pollard_brent(n, c);
    factor_rec(d, out, cnt);
    factor_rec(n / d, out, cnt);
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t va = *(const uint64_t *)a, vb = *(const uint64_t *)b;
    return (va > vb) - (va < vb);
}

static int factor64(uint64_t n, Factor *facs) {
    uint64_t raw[64];
    int rcnt = 0;
    for (int i = 0; i < n_fprimes && fprimes[i] <= 1000; i++) {
        uint64_t sp = fprimes[i];
        if (sp * sp > n) break;
        while (n % sp == 0) { raw[rcnt++] = sp; n /= sp; }
    }
    if (n > 1) {
        if (n < 1000000ULL) raw[rcnt++] = n;
        else factor_rec(n, raw, &rcnt);
    }
    if (rcnt == 0) return 0;
    qsort(raw, (size_t)rcnt, sizeof(uint64_t), cmp_u64);
    int nfac = 0;
    for (int i = 0; i < rcnt; i++) {
        if (nfac > 0 && facs[nfac - 1].p == raw[i]) facs[nfac - 1].e++;
        else { facs[nfac].p = raw[i]; facs[nfac].e = 1; nfac++; }
    }
    return nfac;
}

static int cmp_rule(const void *a, const void *b) {
    const FilterRule *ra = (const FilterRule *)a, *rb = (const FilterRule *)b;
    if (ra->mod != rb->mod) return (ra->mod > rb->mod) - (ra->mod < rb->mod);
    if (ra->rem != rb->rem) return (ra->rem > rb->rem) - (ra->rem < rb->rem);
    return (ra->min_p > rb->min_p) - (ra->min_p < rb->min_p);
}

static int cmp_rule_by_mod(const void *a, const void *b) {
    const FilterRule *ra = (const FilterRule *)a, *rb = (const FilterRule *)b;
    return (ra->mod > rb->mod) - (ra->mod < rb->mod);
}

static void build_filters_and_wheels(void) {
    int cap = 16384;
    FilterRule *raw = (FilterRule *)malloc((size_t)cap * sizeof(FilterRule));
    int cnt = 0;

    for (int i = 4; i < n_fprimes; i++) {
        uint32_t p = fprimes[i];
        uint32_t i840 = modinv32(840U % p, p);
        if (p <= 97) {
            comp_all[n_comp_all] = p;
            comp_all_inv[n_comp_all] = i840;
            n_comp_all++;
            if (p >= 41) {
                comp_big[n_comp_big] = p;
                comp_big_inv[n_comp_big] = i840;
                n_comp_big++;
            }
        }

        if (p % 4 == 3) {
            uint32_t u = p;
            uint32_t m = (u + 1) / 4;
            for (uint32_t prod = 1; prod <= m; prod++) {
                if (m % prod != 0) continue;
                for (uint32_t c = 1; c <= prod; c++) {
                    if (prod % c != 0) continue;
                    uint32_t d = prod / c;
                    uint32_t coef = (uint32_t)(((uint64_t)4 * d * c * c) % u);
                    uint32_t rem = (u - modinv32(coef, u)) % u;
                    uint64_t min_p = ((uint64_t)u * (4ULL * prod - 1ULL)) /
                                     (4ULL * (uint64_t)d * c * c) + 1ULL;
                    if (cnt >= cap) { cap *= 2; raw = (FilterRule *)realloc(raw, (size_t)cap * sizeof(FilterRule)); }
                    raw[cnt++] = (FilterRule){u, rem, min_p, i840, 1, 0, c, d};
                    n_l1_raw++;
                }
            }
        }

        for (int ei = 0; ei < 6; ei++) {
            uint8_t ev = L2_ES[ei];
            if (p % ev == (uint32_t)(ev - 1)) {
                if (cnt + 2 >= cap) { cap *= 2; raw = (FilterRule *)realloc(raw, (size_t)cap * sizeof(FilterRule)); }
                raw[cnt++] = (FilterRule){p, (p - (ev % p)) % p, 4ULL * p, i840, 2, ev, 0, 0};
                raw[cnt++] = (FilterRule){p, (p - modinv32(ev, p)) % p, 4ULL * p, i840, 3, ev, 0, 0};
                n_l2_raw += 2;
            }
        }
    }

    qsort(raw, (size_t)cnt, sizeof(FilterRule), cmp_rule);
    all_rules = (FilterRule *)malloc((size_t)cnt * sizeof(FilterRule));
    big_rules = (FilterRule *)malloc((size_t)cnt * sizeof(FilterRule));
    for (int i = 0; i < cnt; i++) {
        if (n_all_rules == 0 || raw[i].mod != all_rules[n_all_rules - 1].mod ||
            raw[i].rem != all_rules[n_all_rules - 1].rem) {
            all_rules[n_all_rules++] = raw[i];
        }
    }
    free(raw);
    qsort(all_rules, (size_t)n_all_rules, sizeof(FilterRule), cmp_rule_by_mod);

    for (int i = 0; i < n_all_rules; i++) {
        if (all_rules[i].mod <= 37) {
            if (all_rules[i].min_p >= CHUNK_K * 840ULL) {
                fprintf(stderr, "FATAL: wheel rule mod=%u has min_p=%llu >= chunk0 end\n",
                        all_rules[i].mod, (unsigned long long)all_rules[i].min_p);
                exit(3);
            }
        } else {
            big_rules[n_big_rules++] = all_rules[i];
        }
    }

    /* Build 4 wheel rings per Mordell-840 class ri = 0..5 */
    memset(wheelA, 0, sizeof(wheelA));
    memset(wheelB, 0, sizeof(wheelB));
    memset(wheelC, 0, sizeof(wheelC));
    memset(wheelD, 0, sizeof(wheelD));

    for (int ri = 0; ri < 6; ri++) {
        uint32_t r840 = MORDELL_840[ri];
        /* Helper lambda via inline loop over composite primes <= 37 */
        for (int pi = 0; pi < n_comp_all; pi++) {
            uint32_t q = comp_all[pi];
            if (q > 37) continue;
            uint32_t diff = (q - (r840 % q)) % q;
            uint32_t off = (uint32_t)(((uint64_t)diff * comp_all_inv[pi]) % q);
            uint64_t *arr = (q == 11 || q == 13) ? wheelA[ri] :
                            (q == 17 || q == 19) ? wheelB[ri] :
                            (q == 23 || q == 29) ? wheelC[ri] : wheelD[ri];
            uint32_t nbits = ((q == 11 || q == 13) ? PA :
                              (q == 17 || q == 19) ? PB :
                              (q == 23 || q == 29) ? PC : PD) * 64U;
            for (uint32_t j = off; j < nbits; j += q) {
                arr[j >> 6] |= (1ULL << (j & 63));
            }
        }
        /* Modular filter rules <= 37 */
        for (int i = 0; i < n_all_rules; i++) {
            uint32_t q = all_rules[i].mod;
            if (q > 37) continue;
            uint32_t diff = (all_rules[i].rem + q - (r840 % q)) % q;
            uint32_t off = (uint32_t)(((uint64_t)diff * all_rules[i].inv840_m) % q);
            uint64_t *arr = (q == 11 || q == 13) ? wheelA[ri] :
                            (q == 17 || q == 19) ? wheelB[ri] :
                            (q == 23 || q == 29) ? wheelC[ri] : wheelD[ri];
            uint32_t nbits = ((q == 11 || q == 13) ? PA :
                              (q == 17 || q == 19) ? PB :
                              (q == 23 || q == 29) ? PC : PD) * 64U;
            for (uint32_t j = off; j < nbits; j += q) {
                arr[j >> 6] |= (1ULL << (j & 63));
            }
        }
    }
}

static int verify_single_rule(const FilterRule *rl) {
    uint64_t p = rl->min_p;
    uint64_t r = p % rl->mod;
    p += (rl->rem + rl->mod - r) % rl->mod;
    while (p % 4 != 1 || !is_prime64(p)) p += rl->mod;

    if (rl->kind == 1) {
        uint64_t c = rl->c, d = rl->d, prod = c * d, M = 4ULL * prod;
        __uint128_t N = (__uint128_t)4 * d * c * c * p + 1;
        uint64_t u = rl->mod;
        if (N % u != 0 || (u + 1) % M != 0) return 0;
        __uint128_t v = N / u;
        if ((v + 1) % M != 0) return 0;
        __uint128_t a = (u + 1) / M, b = (v + 1) / M;
        if (a == 0 || b == 0) return 0;
        __uint128_t lhs = (__uint128_t)4 * a * b * d;
        if (lhs <= p) return 0;
        __uint128_t e = lhs - p;
        return ((a + b) % e == 0) && ((a + b) / e == c);
    } else if (rl->kind == 2) {
        uint64_t q = rl->mod, ev = rl->e_val;
        if ((p + ev) % 4 != 0) return 0;
        uint64_t K = (p + ev) / 4;
        if (K % q != 0) return 0;
        uint64_t a = 1, b = q, d = K / q;
        return (d > 0) && ((a + b) % ev == 0) && ((__uint128_t)4 * a * b * d == (__uint128_t)p + ev);
    } else if (rl->kind == 3) {
        uint64_t q = rl->mod, ev = rl->e_val;
        if ((p * ev + 1) % 4 != 0) return 0;
        uint64_t Me = (p * ev + 1) / 4;
        if (Me % q != 0) return 0;
        uint64_t a = 1, b = q, d = Me / q;
        return (d > 0) && ((a + b) % ev == 0) && ((__uint128_t)4 * a * b * d == (__uint128_t)p * ev + 1);
    }
    return 0;
}

static int run_filter_selftest(void) {
    int checked = 0;
    int per_kind_e[24][4];
    memset(per_kind_e, 0, sizeof(per_kind_e));
    for (int i = 0; i < n_all_rules && checked < 300; i++) {
        int k = all_rules[i].kind, ev = all_rules[i].e_val;
        int cap = (k == 1) ? 156 : 12;
        if (per_kind_e[ev][k] < cap) {
            if (!verify_single_rule(&all_rules[i])) {
                fprintf(stderr, "SELF-TEST FAILED kind=%d e=%d mod=%u rem=%u\n",
                        k, ev, all_rules[i].mod, all_rules[i].rem);
                return 0;
            }
            per_kind_e[ev][k]++;
            checked++;
        }
    }
    printf("  Filter self-test PASSED: %d/%d rules (all=%d, wheel_<=37=%d, big_>=41=%d)\n",
           checked, checked, n_all_rules, n_all_rules - n_big_rules, n_big_rules);
    return 1;
}

typedef struct {
    uint64_t divs[MAX_DIVS];
    int head[E_MAX + 1];
    int next_node[MAX_DIVS];
} Scratch;

typedef struct { int e; uint64_t a, b, c, d; } Witness;

static int find_pair_mod_e(uint64_t M, int e, Scratch *sc, Witness *w) {
    Factor facs[MAX_FACTORS];
    int nfac = factor64(M, facs);
    int nd = 1;
    sc->divs[0] = 1;
    for (int i = 0; i < nfac; i++) {
        int cur = nd;
        uint64_t pp = 1;
        for (int k = 1; k <= facs[i].e; k++) {
            pp *= facs[i].p;
            for (int j = 0; j < cur; j++) {
                if (nd >= MAX_DIVS) break;
                sc->divs[nd++] = sc->divs[j] * pp;
            }
            if (nd >= MAX_DIVS) break;
        }
        if (nd >= MAX_DIVS) break;
    }
    for (int r = 0; r < e; r++) sc->head[r] = -1;
    for (int i = 0; i < nd; i++) {
        int r = (int)(sc->divs[i] % (uint64_t)e);
        sc->next_node[i] = sc->head[r];
        sc->head[r] = i;
    }
    for (int r = 0; r <= e / 2; r++) {
        int ia = sc->head[r];
        if (ia < 0) continue;
        int comp = (r == 0) ? 0 : (e - r);
        int ib0 = sc->head[comp];
        if (ib0 < 0) continue;
        for (int i = ia; i >= 0; i = sc->next_node[i]) {
            uint64_t a = sc->divs[i], q = M / a;
            int sj = (r == comp) ? i : ib0;
            for (int j = sj; j >= 0; j = sc->next_node[j]) {
                uint64_t b = sc->divs[j];
                if (b <= q && (q % b) == 0) {
                    uint64_t a0 = (a <= b) ? a : b, b0 = (a <= b) ? b : a;
                    w->e = e; w->a = a0; w->b = b0;
                    w->d = q / b; w->c = (a0 + b0) / (uint64_t)e;
                    return 1;
                }
            }
        }
    }
    return 0;
}

typedef struct {
    uint64_t p;
    int min_e;
    int type;
    Witness w;
} SurvivorRec;

static void insert_top(SurvivorRec *arr, int *cnt, const SurvivorRec *rec) {
    if (*cnt == TOP_K) {
        if (rec->min_e < arr[TOP_K - 1].min_e ||
            (rec->min_e == arr[TOP_K - 1].min_e && rec->p >= arr[TOP_K - 1].p)) return;
    }
    int pos = (*cnt < TOP_K) ? (*cnt)++ : (TOP_K - 1);
    arr[pos] = *rec;
    while (pos > 0) {
        if (arr[pos].min_e > arr[pos - 1].min_e ||
            (arr[pos].min_e == arr[pos - 1].min_e && arr[pos].p < arr[pos - 1].p)) {
            SurvivorRec t = arr[pos]; arr[pos] = arr[pos - 1]; arr[pos - 1] = t;
            pos--;
        } else break;
    }
}

typedef struct {
    int tid;
    uint64_t n_max;
    uint64_t total_k;
    uint64_t ci_start;
    uint64_t ci_end;
    uint64_t raw_cands;
    uint64_t surviving_primes;
    uint64_t unresolved;
    SurvivorRec top[TOP_K];
    int n_top;
} WorkerCtx;

static void *worker(void *arg) {
    WorkerCtx *ctx = (WorkerCtx *)arg;
    if (ctx->ci_start >= ctx->ci_end) return NULL;

    uint64_t *bits = (uint64_t *)malloc(CHUNK_WORDS * sizeof(uint64_t));
    uint64_t *off_comp = (uint64_t *)malloc((size_t)n_comp_big * sizeof(uint64_t));
    uint64_t *off_rule = (uint64_t *)malloc((size_t)n_big_rules * sizeof(uint64_t));
    Scratch *sc = (Scratch *)malloc(sizeof(Scratch));
    if (!bits || !off_comp || !off_rule || !sc) { fprintf(stderr, "OOM\n"); exit(1); }

    for (int ri = 0; ri < 6; ri++) {
        uint32_t r840 = MORDELL_840[ri];
        uint64_t k_init = ctx->ci_start * CHUNK_K;

        /* Precompute initial offsets for rules >= 41 at k_init */
        for (int pi = 0; pi < n_comp_big; pi++) {
            uint32_t q = comp_big[pi];
            uint64_t base_mod = (k_init * 840ULL + r840) % q;
            uint32_t diff = (q - (uint32_t)base_mod) % q;
            uint64_t off = ((uint64_t)diff * comp_big_inv[pi]) % q;
            if ((k_init + off) * 840ULL + r840 == q) off += q;
            off_comp[pi] = off;
        }
        for (int i = 0; i < n_big_rules; i++) {
            const FilterRule *rl = &big_rules[i];
            uint32_t mod = rl->mod;
            uint64_t base_mod = (k_init * 840ULL + r840) % mod;
            uint32_t diff = (rl->rem + mod - (uint32_t)base_mod) % mod;
            uint64_t off = ((uint64_t)diff * rl->inv840_m) % mod;
            uint64_t p_first = (k_init + off) * 840ULL + r840;
            if (p_first < rl->min_p) {
                uint64_t need = rl->min_p - p_first;
                uint64_t step_p = (uint64_t)mod * 840ULL;
                off += ((need + step_p - 1ULL) / step_p) * mod;
            }
            off_rule[i] = off;
        }

        const uint64_t *patA = wheelA[ri];
        const uint64_t *patB = wheelB[ri];
        const uint64_t *patC = wheelC[ri];
        const uint64_t *patD = wheelD[ri];

        for (uint64_t ci = ctx->ci_start; ci < ctx->ci_end; ci++) {
            uint64_t k0 = ci * CHUNK_K;
            uint64_t k_len = (k0 + CHUNK_K <= ctx->total_k) ? CHUNK_K : (ctx->total_k - k0);

            if (ci == 0) {
                /* Exact scalar path for chunk 0 (protects small primes & min_p) */
                memset(bits, 0, CHUNK_WORDS * sizeof(uint64_t));
                if (r840 <= 7) bits[0] |= 1ULL;
                for (int pi = 0; pi < n_comp_all; pi++) {
                    uint32_t q = comp_all[pi];
                    if (q > 37) continue;
                    uint32_t diff = (q - (r840 % q)) % q;
                    uint64_t off = ((uint64_t)diff * comp_all_inv[pi]) % q;
                    if (off * 840ULL + r840 == q) off += q;
                    for (uint64_t j = off; j < k_len; j += q) bits[j >> 6] |= (1ULL << (j & 63));
                }
                for (int i = 0; i < n_all_rules; i++) {
                    if (all_rules[i].mod > 37) continue;
                    uint32_t mod = all_rules[i].mod;
                    uint32_t diff = (all_rules[i].rem + mod - (r840 % mod)) % mod;
                    uint64_t off = ((uint64_t)diff * all_rules[i].inv840_m) % mod;
                    uint64_t p_first = off * 840ULL + r840;
                    if (p_first < all_rules[i].min_p) {
                        uint64_t need = all_rules[i].min_p - p_first;
                        uint64_t step_p = (uint64_t)mod * 840ULL;
                        off += ((need + step_p - 1ULL) / step_p) * mod;
                    }
                    for (uint64_t j = off; j < k_len; j += mod) bits[j >> 6] |= (1ULL << (j & 63));
                }
            } else {
                /* BLAZING 4-wheel word-parallel initialization (replaces memset + all 11..37 loops!) */
                uint64_t w0 = k0 >> 6;
                uint32_t ia = (uint32_t)(w0 % PA);
                uint32_t ib = (uint32_t)(w0 % PB);
                uint32_t ic = (uint32_t)(w0 % PC);
                uint32_t id = (uint32_t)(w0 % PD);
                uint64_t n_words_fill = (k_len + 63ULL) >> 6;
                for (uint64_t wi = 0; wi < n_words_fill; wi++) {
                    bits[wi] = patA[ia] | patB[ib] | patC[ic] | patD[id];
                    if (++ia == PA) ia = 0;
                    if (++ib == PB) ib = 0;
                    if (++ic == PC) ic = 0;
                    if (++id == PD) id = 0;
                }
            }

            if (k_len < CHUNK_K) {
                uint64_t tail = k_len & 63ULL;
                if (tail) bits[k_len >> 6] |= (~0ULL << tail);
            }
            if ((k0 + k_len - 1ULL) * 840ULL + r840 > ctx->n_max) {
                for (uint64_t j = k_len; j > 0; j--) {
                    if ((k0 + j - 1ULL) * 840ULL + r840 > ctx->n_max) bits[(j - 1) >> 6] |= (1ULL << ((j - 1) & 63));
                    else break;
                }
            }

            /* Remaining composite filters (41..97, zero division!) */
            for (int pi = 0; pi < n_comp_big; pi++) {
                uint32_t q = comp_big[pi];
                uint64_t j = off_comp[pi];
                for (; j < k_len; j += q) bits[j >> 6] |= (1ULL << (j & 63));
                off_comp[pi] = j - k_len;
            }

            /* Remaining modular reverse filters (>= 41, zero division!) */
            for (int i = 0; i < n_big_rules; i++) {
                uint32_t mod = big_rules[i].mod;
                uint64_t j = off_rule[i];
                for (; j < k_len; j += mod) bits[j >> 6] |= (1ULL << (j & 63));
                off_rule[i] = j - k_len;
            }

            uint64_t n_words = (k_len + 63ULL) >> 6;
            for (uint64_t wi = 0; wi < n_words; wi++) {
                uint64_t w = ~bits[wi];
                while (w) {
                    int b = __builtin_ctzll(w);
                    w &= w - 1ULL;
                    uint64_t j = (wi << 6) + (uint64_t)b;
                    if (j >= k_len) break;
                    uint64_t p = (k0 + j) * 840ULL + r840;
                    if (p <= 7 || p > ctx->n_max) continue;
                    ctx->raw_cands++;
                    if (!is_prime64(p)) continue;
                    ctx->surviving_primes++;

                    int found = 0;
                    Witness wit = {0};
                    int wtype = 0;
                    for (int e = 3; e <= E_MAX; e += 4) {
                        uint64_t K_e = (p + (uint64_t)e) / 4ULL;
                        if (find_pair_mod_e(K_e, e, sc, &wit)) {
                            if ((__uint128_t)4 * wit.a * wit.b * wit.d != (__uint128_t)p + (uint64_t)e ||
                                (wit.a + wit.b) % (uint64_t)e != 0) {
                                fprintf(stderr, "FATAL T2 p=%llu e=%d\n", (unsigned long long)p, e);
                                exit(2);
                            }
                            found = 1; wtype = 2; break;
                        }
                        uint64_t M_e = (p * (uint64_t)e + 1ULL) / 4ULL;
                        if (find_pair_mod_e(M_e, e, sc, &wit)) {
                            if ((__uint128_t)4 * wit.a * wit.b * wit.d != (__uint128_t)p * (uint64_t)e + 1ULL ||
                                (wit.a + wit.b) % (uint64_t)e != 0) {
                                fprintf(stderr, "FATAL T1 p=%llu e=%d\n", (unsigned long long)p, e);
                                exit(2);
                            }
                            found = 1; wtype = 1; break;
                        }
                    }
                    if (!found) {
                        ctx->unresolved++;
                        fprintf(stderr, "UNRESOLVED p=%llu\n", (unsigned long long)p);
                    } else {
                        SurvivorRec rec = {p, wit.e, wtype, wit};
                        insert_top(ctx->top, &ctx->n_top, &rec);
                    }
                }
            }
        }
    }

    free(bits);
    free(off_comp);
    free(off_rule);
    free(sc);
    return NULL;
}

int main(int argc, char **argv) {
    uint64_t n_max = DEFAULT_N_MAX;
    if (argc >= 2) n_max = strtoull(argv[1], NULL, 10);

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    printf("==========================================================================\n");
    printf("STAGE 6C: 64-BIT 4-WHEEL WORD-PARALLEL C SIEVE <= %llu\n",
           (unsigned long long)n_max);
    printf("==========================================================================\n");

    init_primes();
    build_filters_and_wheels();
    if (!run_filter_selftest()) return 1;

    uint64_t total_k = (n_max / 840ULL) + 1ULL;
    uint64_t n_chunks = (total_k + CHUNK_K - 1ULL) / CHUNK_K;
    uint64_t mordell_cands = total_k * 6ULL;
    uint64_t per_thread = (n_chunks + NUM_THREADS - 1ULL) / NUM_THREADS;

    pthread_t threads[NUM_THREADS];
    WorkerCtx *ctxs = (WorkerCtx *)calloc(NUM_THREADS, sizeof(WorkerCtx));
    for (int i = 0; i < NUM_THREADS; i++) {
        ctxs[i].tid = i;
        ctxs[i].n_max = n_max;
        ctxs[i].total_k = total_k;
        ctxs[i].ci_start = (uint64_t)i * per_thread;
        uint64_t ce = (uint64_t)(i + 1) * per_thread;
        ctxs[i].ci_end = (ce < n_chunks) ? ce : n_chunks;
        pthread_create(&threads[i], NULL, worker, &ctxs[i]);
    }
    for (int i = 0; i < NUM_THREADS; i++) pthread_join(threads[i], NULL);

    uint64_t raw_cands = 0, surv_primes = 0, unresolved = 0;
    SurvivorRec g_top[TOP_K];
    int ng = 0;
    for (int i = 0; i < NUM_THREADS; i++) {
        raw_cands += ctxs[i].raw_cands;
        surv_primes += ctxs[i].surviving_primes;
        unresolved += ctxs[i].unresolved;
        for (int j = 0; j < ctxs[i].n_top; j++) insert_top(g_top, &ng, &ctxs[i].top[j]);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    double elim_pct = 100.0 * (1.0 - (double)raw_cands / (double)mordell_cands);
    double proj_1e15_min = (elapsed * (1e15 / (double)n_max)) / 60.0;

    printf("  Mordell-840 candidates : %llu\n", (unsigned long long)mordell_cands);
    printf("  Raw bitset survivors   : %llu (%.5f%% eliminated BEFORE Miller-Rabin!)\n",
           (unsigned long long)raw_cands, elim_pct);
    printf("  Surviving primes solved: %llu\n", (unsigned long long)surv_primes);
    printf("  Unresolved             : %llu\n", (unsigned long long)unresolved);
    printf("  Wall-clock time        : %.3f s\n", elapsed);
    printf("  Effective throughput   : %.2e integers/s\n", (double)n_max / elapsed);
    printf("  Projected 10^15 time   : %.1f min\n", proj_1e15_min);

    FILE *fp = fopen("stage6_fast_wheel.json", "w");
    if (fp) {
        fprintf(fp, "{\n");
        fprintf(fp, "  \"n_max\": %llu,\n", (unsigned long long)n_max);
        fprintf(fp, "  \"mordell_cands\": %llu,\n", (unsigned long long)mordell_cands);
        fprintf(fp, "  \"raw_cands_surviving\": %llu,\n", (unsigned long long)raw_cands);
        fprintf(fp, "  \"elim_pct_before_mr\": %.6f,\n", elim_pct);
        fprintf(fp, "  \"surviving_primes\": %llu,\n", (unsigned long long)surv_primes);
        fprintf(fp, "  \"unresolved\": %llu,\n", (unsigned long long)unresolved);
        fprintf(fp, "  \"elapsed_s\": %.4f,\n", elapsed);
        fprintf(fp, "  \"ints_per_s\": %.2f,\n", (double)n_max / elapsed);
        fprintf(fp, "  \"projected_1e15_min\": %.2f\n", proj_1e15_min);
        fprintf(fp, "}\n");
        fclose(fp);
    }

    free(all_rules);
    free(big_rules);
    free(ctxs);
    return (unresolved == 0) ? 0 : 1;
}
