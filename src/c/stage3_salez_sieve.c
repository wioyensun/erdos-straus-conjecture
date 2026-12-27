/* Stage 3: Native C (-O3, 16-thread) Segmented Salez-Style Modular Reverse Sieve to 10^10.
 *
 * Covers ALL Mordell-840 primes p <= 10,000,000,000 (10^10) across the 6 Mordell classes
 * {1, 121, 169, 289, 361, 529} (mod 840).
 *
 *   Layer 1: Type II prime filters (u <= 3000, u % 4 == 3, prod | (u+1)/4, c | prod)
 *            p ≡ -(4*d*c^2)^(-1) (mod u), p >= min_p
 *   Layer 2: e = 3 Type I & Type II prime filters (q <= 3000, q % 3 == 2)
 *            Type II: p ≡ -3 (mod q), min_p = 4*q
 *            Type I : p ≡ -3^(-1) (mod q), min_p = 4*q
 *
 * Before sieving, runs a mandatory self-test on 200 filter rules verifying exact
 * 128-bit reduced equations (4*a*b*d == p*e+1 or p+e, e | a+b).
 * Every surviving prime p <= 10^10 is then solved exactly in C with 128-bit verification.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

#define N_MAX 10000000000ULL
#define SIEVE_PRIME_LIMIT 100000U
#define FILTER_PRIME_LIMIT 3000U
#define CHUNK_K 262144ULL
#define NUM_THREADS 16
#define E_MAX 2000
#define MAX_FACTORS 32
#define MAX_DIVS 65536
#define TOP_K 10

static const uint32_t MORDELL_840[6] = {1, 121, 169, 289, 361, 529};

static uint32_t primes[10000];
static int n_primes = 0;

/* Precomputed 840^(-1) mod q for each prime q >= 11 */
static uint32_t inv840[10000];

typedef struct {
    uint32_t mod;
    uint32_t rem;     /* p ≡ rem (mod mod) */
    uint64_t min_p;   /* rule guaranteed valid for all p >= min_p */
    uint32_t kind;    /* 1=L1 Type II, 2=L2 Type II e=3, 3=L2 Type I e=3 */
    uint32_t c, d;    /* witness params for L1 */
    uint32_t inv840_m;/* 840^(-1) mod mod */
} FilterRule;

static FilterRule *l1_rules = NULL;
static int n_l1 = 0;
static FilterRule *l2_rules = NULL;
static int n_l2 = 0;

static void init_primes(void) {
    uint8_t *is_comp = (uint8_t *)calloc(SIEVE_PRIME_LIMIT + 1, 1);
    for (uint32_t i = 2; i <= SIEVE_PRIME_LIMIT; i++) {
        if (!is_comp[i]) {
            primes[n_primes++] = i;
            if ((uint64_t)i * i <= SIEVE_PRIME_LIMIT) {
                for (uint32_t j = i * i; j <= SIEVE_PRIME_LIMIT; j += i) is_comp[j] = 1;
            }
        }
    }
    free(is_comp);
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
    for (int i = 0; i < n_primes && primes[i] <= 1000; i++) {
        uint64_t sp = primes[i];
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
    const FilterRule *ra = (const FilterRule *)a;
    const FilterRule *rb = (const FilterRule *)b;
    if (ra->mod != rb->mod) return (ra->mod > rb->mod) - (ra->mod < rb->mod);
    if (ra->rem != rb->rem) return (ra->rem > rb->rem) - (ra->rem < rb->rem);
    return (ra->min_p > rb->min_p) - (ra->min_p < rb->min_p);
}

static void build_filters(void) {
    int cap1 = 32768, cap2 = 4096;
    FilterRule *raw1 = (FilterRule *)malloc((size_t)cap1 * sizeof(FilterRule));
    FilterRule *raw2 = (FilterRule *)malloc((size_t)cap2 * sizeof(FilterRule));
    int r1 = 0, r2 = 0;

    for (int i = 4; i < n_primes; i++) {
        uint32_t p = primes[i];
        inv840[i] = modinv32(840U % p, p);
        if (p > FILTER_PRIME_LIMIT) continue;

        /* Layer 1: Type II prime filters for u ≡ 3 (mod 4) */
        if (p % 4 == 3) {
            uint32_t u = p;
            uint32_t m = (u + 1) / 4;
            uint32_t inv840_u = inv840[i];
            for (uint32_t prod = 1; prod <= m; prod++) {
                if (m % prod != 0) continue;
                for (uint32_t c = 1; c <= prod; c++) {
                    if (prod % c != 0) continue;
                    uint32_t d = prod / c;
                    uint32_t coef = (uint32_t)(((uint64_t)4 * d * c * c) % u);
                    uint32_t inv_coef = modinv32(coef, u);
                    uint32_t rem = (u - inv_coef) % u;
                    uint64_t num = (uint64_t)u * (4ULL * prod - 1ULL);
                    uint64_t den = 4ULL * (uint64_t)d * (uint64_t)c * (uint64_t)c;
                    uint64_t min_p = num / den + 1ULL;
                    if (r1 >= cap1) {
                        cap1 *= 2;
                        raw1 = (FilterRule *)realloc(raw1, (size_t)cap1 * sizeof(FilterRule));
                    }
                    raw1[r1].mod = u;
                    raw1[r1].rem = rem;
                    raw1[r1].min_p = min_p;
                    raw1[r1].kind = 1;
                    raw1[r1].c = c;
                    raw1[r1].d = d;
                    raw1[r1].inv840_m = inv840_u;
                    r1++;
                }
            }
        }

        /* Layer 2: e = 3 Type I & Type II prime filters for q ≡ 2 (mod 3) */
        if (p % 3 == 2) {
            uint32_t q = p;
            uint32_t inv840_q = inv840[i];
            if (r2 + 2 >= cap2) {
                cap2 *= 2;
                raw2 = (FilterRule *)realloc(raw2, (size_t)cap2 * sizeof(FilterRule));
            }
            /* Type II e = 3: p ≡ -3 (mod q) */
            raw2[r2].mod = q;
            raw2[r2].rem = (q - (3U % q)) % q;
            raw2[r2].min_p = 4ULL * q;
            raw2[r2].kind = 2;
            raw2[r2].c = 0; raw2[r2].d = 0;
            raw2[r2].inv840_m = inv840_q;
            r2++;

            /* Type I e = 3: p ≡ -3^(-1) (mod q) */
            uint32_t inv3 = modinv32(3U, q);
            raw2[r2].mod = q;
            raw2[r2].rem = (q - inv3) % q;
            raw2[r2].min_p = 4ULL * q;
            raw2[r2].kind = 3;
            raw2[r2].c = 0; raw2[r2].d = 0;
            raw2[r2].inv840_m = inv840_q;
            r2++;
        }
    }

    /* Deduplicate (mod, rem) keeping smallest min_p */
    qsort(raw1, (size_t)r1, sizeof(FilterRule), cmp_rule);
    l1_rules = (FilterRule *)malloc((size_t)r1 * sizeof(FilterRule));
    for (int i = 0; i < r1; i++) {
        if (n_l1 == 0 || raw1[i].mod != l1_rules[n_l1 - 1].mod || raw1[i].rem != l1_rules[n_l1 - 1].rem) {
            l1_rules[n_l1++] = raw1[i];
        }
    }
    free(raw1);

    qsort(raw2, (size_t)r2, sizeof(FilterRule), cmp_rule);
    l2_rules = (FilterRule *)malloc((size_t)r2 * sizeof(FilterRule));
    for (int i = 0; i < r2; i++) {
        if (n_l2 == 0 || raw2[i].mod != l2_rules[n_l2 - 1].mod || raw2[i].rem != l2_rules[n_l2 - 1].rem) {
            l2_rules[n_l2++] = raw2[i];
        }
    }
    free(raw2);
}

static int verify_single_rule(const FilterRule *rl) {
    /* Pick first prime p >= rl->min_p with p ≡ rl->rem (mod rl->mod) and p % 4 == 1 */
    uint64_t p = rl->min_p;
    uint64_t r = p % rl->mod;
    p += (rl->rem + rl->mod - r) % rl->mod;
    while (p % 4 != 1 || !is_prime64(p)) {
        p += rl->mod;
    }

    if (rl->kind == 1) {
        uint64_t c = rl->c, d = rl->d, prod = c * d;
        uint64_t M = 4ULL * prod;
        __uint128_t N = (__uint128_t)4 * d * c * c * p + 1;
        uint64_t u = rl->mod;
        if (N % u != 0 || (u + 1) % M != 0) return 0;
        __uint128_t v = N / u;
        if ((v + 1) % M != 0) return 0;
        __uint128_t a = (u + 1) / M;
        __uint128_t b = (v + 1) / M;
        if (a == 0 || b == 0) return 0;
        __uint128_t lhs = (__uint128_t)4 * a * b * d;
        if (lhs <= p) return 0;
        __uint128_t e = lhs - p;
        return ((a + b) % e == 0) && ((a + b) / e == c);
    } else if (rl->kind == 2) {
        uint64_t q = rl->mod;
        if ((p + 3) % 4 != 0) return 0;
        uint64_t K = (p + 3) / 4;
        if (K % q != 0) return 0;
        uint64_t a = 1, b = q, d = K / q;
        return (d > 0) && ((a + b) % 3 == 0) && ((__uint128_t)4 * a * b * d == (__uint128_t)p + 3);
    } else if (rl->kind == 3) {
        uint64_t q = rl->mod;
        if ((3 * p + 1) % 4 != 0) return 0;
        uint64_t M3 = (3 * p + 1) / 4;
        if (M3 % q != 0) return 0;
        uint64_t a = 1, b = q, d = M3 / q;
        return (d > 0) && ((a + b) % 3 == 0) && ((__uint128_t)4 * a * b * d == (__uint128_t)3 * p + 1);
    }
    return 0;
}

static int run_filter_selftest(void) {
    int checked = 0;
    int step1 = (n_l1 > 120) ? (n_l1 / 120) : 1;
    for (int i = 0; i < n_l1 && checked < 120; i += step1) {
        if (!verify_single_rule(&l1_rules[i])) {
            fprintf(stderr, "FILTER SELF-TEST FAILED on L1 rule mod=%u rem=%u c=%u d=%u\n",
                    l1_rules[i].mod, l1_rules[i].rem, l1_rules[i].c, l1_rules[i].d);
            return 0;
        }
        checked++;
    }
    int step2 = (n_l2 > 80) ? (n_l2 / 80) : 1;
    int c2 = 0;
    for (int i = 0; i < n_l2 && c2 < 80; i += step2) {
        if (!verify_single_rule(&l2_rules[i])) {
            fprintf(stderr, "FILTER SELF-TEST FAILED on L2 rule kind=%u mod=%u rem=%u\n",
                    l2_rules[i].kind, l2_rules[i].mod, l2_rules[i].rem);
            return 0;
        }
        checked++;
        c2++;
    }
    printf("  Filter self-test PASSED: %d/%d rules (L1=%d, L2=%d total rules)\n",
           checked, checked, n_l1, n_l2);
    return 1;
}

typedef struct {
    uint64_t divs[MAX_DIVS];
    int head[E_MAX + 1];
    int next_node[MAX_DIVS];
} Scratch;

typedef struct {
    int e;
    uint64_t a, b, c, d;
} Witness;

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
            uint64_t a = sc->divs[i];
            uint64_t q = M / a;
            int start_j = (r == comp) ? i : ib0;
            for (int j = start_j; j >= 0; j = sc->next_node[j]) {
                uint64_t b = sc->divs[j];
                if (b <= q && (q % b) == 0) {
                    uint64_t a0 = (a <= b) ? a : b;
                    uint64_t b0 = (a <= b) ? b : a;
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
    int type; /* 1 or 2 */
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
    uint64_t total_k;
    uint64_t n_chunks;
    uint64_t primes_count;
    uint64_t after_l1;
    uint64_t after_l2;
    uint64_t unresolved;
    SurvivorRec top[TOP_K];
    int n_top;
} WorkerCtx;

static void mark_rule(uint8_t *state, uint64_t k0, uint64_t k_len, uint32_t r840,
                      const FilterRule *rl, uint8_t mark_val) {
    uint32_t mod = rl->mod;
    uint64_t base_mod = (k0 * 840ULL + r840) % mod;
    uint32_t diff = (rl->rem + mod - (uint32_t)base_mod) % mod;
    uint64_t off = ((uint64_t)diff * rl->inv840_m) % mod;

    /* Ensure p = (k0 + off)*840 + r840 >= rl->min_p */
    uint64_t p_first = (k0 + off) * 840ULL + r840;
    if (p_first < rl->min_p) {
        uint64_t need = rl->min_p - p_first;
        uint64_t step_p = (uint64_t)mod * 840ULL;
        uint64_t skip = (need + step_p - 1ULL) / step_p;
        off += skip * mod;
    }
    for (uint64_t j = off; j < k_len; j += mod) {
        if (state[j] == 0) state[j] = mark_val;
    }
}

static void *worker(void *arg) {
    WorkerCtx *ctx = (WorkerCtx *)arg;
    uint8_t *state = (uint8_t *)malloc(CHUNK_K);
    Scratch *sc = (Scratch *)malloc(sizeof(Scratch));
    if (!state || !sc) { fprintf(stderr, "OOM\n"); exit(1); }

    for (uint64_t ci = (uint64_t)ctx->tid; ci < ctx->n_chunks; ci += NUM_THREADS) {
        uint64_t k0 = ci * CHUNK_K;
        uint64_t k_len = (k0 + CHUNK_K <= ctx->total_k) ? CHUNK_K : (ctx->total_k - k0);

        for (int ri = 0; ri < 6; ri++) {
            uint32_t r840 = MORDELL_840[ri];
            memset(state, 0, (size_t)k_len);

            /* Mark p <= 7 and p > N_MAX as composite/out-of-range (state = 1) */
            if (k0 == 0 && r840 <= 7) state[0] = 1;
            uint64_t p_end = (k0 + k_len - 1ULL) * 840ULL + r840;
            if (p_end > N_MAX) {
                for (uint64_t j = k_len; j > 0; j--) {
                    uint64_t pj = (k0 + j - 1ULL) * 840ULL + r840;
                    if (pj > N_MAX) state[j - 1] = 1;
                    else break;
                }
            }

            /* 1. Exact primality sieve using all primes 11 <= q <= 100,000 */
            for (int pi = 4; pi < n_primes; pi++) {
                uint32_t q = primes[pi];
                if ((uint64_t)q * q > p_end) break;
                uint64_t base_mod = (k0 * 840ULL + r840) % q;
                uint32_t diff = (q - (uint32_t)base_mod) % q;
                uint64_t off = ((uint64_t)diff * inv840[pi]) % q;
                uint64_t p_first = (k0 + off) * 840ULL + r840;
                if (p_first == q) off += q;
                for (uint64_t j = off; j < k_len; j += q) state[j] = 1;
            }

            /* 2. Apply Layer 1 (Type II modular filters) */
            for (int i = 0; i < n_l1; i++) {
                mark_rule(state, k0, k_len, r840, &l1_rules[i], 2);
            }

            /* 3. Apply Layer 2 (e = 3 modular filters) */
            for (int i = 0; i < n_l2; i++) {
                mark_rule(state, k0, k_len, r840, &l2_rules[i], 3);
            }

            /* 4. Tally and solve EVERY surviving prime exactly */
            for (uint64_t j = 0; j < k_len; j++) {
                uint8_t st = state[j];
                if (st == 1) continue;
                ctx->primes_count++;
                if (st == 2) continue;
                ctx->after_l1++;
                if (st == 3) continue;
                ctx->after_l2++;

                uint64_t p = (k0 + j) * 840ULL + r840;
                int found = 0;
                Witness w = {0};
                int wtype = 0;
                for (int e = 3; e <= E_MAX; e += 4) {
                    /* Type II check first */
                    uint64_t K_e = (p + (uint64_t)e) / 4ULL;
                    if (find_pair_mod_e(K_e, e, sc, &w)) {
                        if ((__uint128_t)4 * w.a * w.b * w.d != (__uint128_t)p + (uint64_t)e ||
                            (w.a + w.b) % (uint64_t)e != 0) {
                            fprintf(stderr, "FATAL T2 verify p=%llu e=%d\n", (unsigned long long)p, e);
                            exit(2);
                        }
                        found = 1; wtype = 2; break;
                    }
                    /* Type I check */
                    uint64_t M_e = (p * (uint64_t)e + 1ULL) / 4ULL;
                    if (find_pair_mod_e(M_e, e, sc, &w)) {
                        if ((__uint128_t)4 * w.a * w.b * w.d != (__uint128_t)p * (uint64_t)e + 1ULL ||
                            (w.a + w.b) % (uint64_t)e != 0) {
                            fprintf(stderr, "FATAL T1 verify p=%llu e=%d\n", (unsigned long long)p, e);
                            exit(2);
                        }
                        found = 1; wtype = 1; break;
                    }
                }
                if (!found) {
                    ctx->unresolved++;
                    fprintf(stderr, "UNRESOLVED SURVIVOR p=%llu\n", (unsigned long long)p);
                } else {
                    SurvivorRec rec = {p, w.e, wtype, w};
                    insert_top(ctx->top, &ctx->n_top, &rec);
                }
            }
        }
    }
    free(state);
    free(sc);
    return NULL;
}

int main(void) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    printf("==========================================================================\n");
    printf("STAGE 3: NATIVE C (-O3, 16-THREAD) SALEZ MODULAR REVERSE SIEVE <= 1e10\n");
    printf("==========================================================================\n");

    init_primes();
    build_filters();
    if (!run_filter_selftest()) return 1;

    uint64_t total_k = (N_MAX / 840ULL) + 1ULL;
    uint64_t n_chunks = (total_k + CHUNK_K - 1ULL) / CHUNK_K;

    pthread_t threads[NUM_THREADS];
    WorkerCtx *ctxs = (WorkerCtx *)calloc(NUM_THREADS, sizeof(WorkerCtx));
    for (int i = 0; i < NUM_THREADS; i++) {
        ctxs[i].tid = i;
        ctxs[i].total_k = total_k;
        ctxs[i].n_chunks = n_chunks;
        pthread_create(&threads[i], NULL, worker, &ctxs[i]);
    }
    for (int i = 0; i < NUM_THREADS; i++) pthread_join(threads[i], NULL);

    uint64_t primes_cnt = 0, after_l1 = 0, after_l2 = 0, unresolved = 0;
    SurvivorRec g_top[TOP_K];
    int ng = 0;
    for (int i = 0; i < NUM_THREADS; i++) {
        primes_cnt += ctxs[i].primes_count;
        after_l1 += ctxs[i].after_l1;
        after_l2 += ctxs[i].after_l2;
        unresolved += ctxs[i].unresolved;
        for (int j = 0; j < ctxs[i].n_top; j++) insert_top(g_top, &ng, &ctxs[i].top[j]);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;

    double l1_elim = 100.0 * (1.0 - (double)after_l1 / (double)primes_cnt);
    double l2_elim = 100.0 * (1.0 - (double)after_l2 / (double)primes_cnt);

    printf("  Range N_max            : %llu (10^10)\n", (unsigned long long)N_MAX);
    printf("  Mordell-840 primes     : %llu\n", (unsigned long long)primes_cnt);
    printf("  Survivors after Layer 1: %llu (%.2f%% eliminated by Type II filters)\n",
           (unsigned long long)after_l1, l1_elim);
    printf("  Survivors after Layer 2: %llu (%.2f%% total eliminated before exact solve)\n",
           (unsigned long long)after_l2, l2_elim);
    printf("  Unresolved survivors   : %llu\n", (unsigned long long)unresolved);
    printf("  Wall-clock time        : %.3f s\n", elapsed);
    printf("  Throughput             : %.2e integers/s | %.0f Mordell primes/s\n",
           (double)N_MAX / elapsed, (double)primes_cnt / elapsed);
    printf("  Top 10 Hardest Survivors (largest min_e):\n");
    for (int i = 0; i < ng; i++) {
        printf("    #%2d p=%10llu  min_e=%3d  (Type %s, a=%llu, b=%llu, c=%llu, d=%llu)\n",
               i + 1, (unsigned long long)g_top[i].p, g_top[i].min_e,
               g_top[i].type == 1 ? "I " : "II",
               (unsigned long long)g_top[i].w.a, (unsigned long long)g_top[i].w.b,
               (unsigned long long)g_top[i].w.c, (unsigned long long)g_top[i].w.d);
    }

    FILE *fp = fopen("stage3_sieve.json", "w");
    if (fp) {
        fprintf(fp, "{\n");
        fprintf(fp, "  \"n_max\": %llu,\n", (unsigned long long)N_MAX);
        fprintf(fp, "  \"n_l1_rules\": %d,\n  \"n_l2_rules\": %d,\n", n_l1, n_l2);
        fprintf(fp, "  \"mordell_primes\": %llu,\n", (unsigned long long)primes_cnt);
        fprintf(fp, "  \"after_l1\": %llu,\n  \"after_l2\": %llu,\n",
                (unsigned long long)after_l1, (unsigned long long)after_l2);
        fprintf(fp, "  \"l1_elim_pct\": %.4f,\n  \"total_elim_pct\": %.4f,\n", l1_elim, l2_elim);
        fprintf(fp, "  \"unresolved\": %llu,\n", (unsigned long long)unresolved);
        fprintf(fp, "  \"elapsed_s\": %.4f,\n", elapsed);
        fprintf(fp, "  \"ints_per_s\": %.2f,\n  \"mordell_primes_per_s\": %.2f,\n",
                (double)N_MAX / elapsed, (double)primes_cnt / elapsed);
        fprintf(fp, "  \"top_survivors\": [\n");
        for (int i = 0; i < ng; i++) {
            fprintf(fp,
                "    {\"p\": %llu, \"min_e\": %d, \"type\": \"%s\", \"a\": %llu, \"b\": %llu, \"c\": %llu, \"d\": %llu}%s\n",
                (unsigned long long)g_top[i].p, g_top[i].min_e,
                g_top[i].type == 1 ? "I" : "II",
                (unsigned long long)g_top[i].w.a, (unsigned long long)g_top[i].w.b,
                (unsigned long long)g_top[i].w.c, (unsigned long long)g_top[i].w.d,
                (i + 1 < ng) ? "," : "");
        }
        fprintf(fp, "  ]\n}\n");
        fclose(fp);
    }

    free(l1_rules);
    free(l2_rules);
    free(ctxs);
    return (unresolved == 0) ? 0 : 1;
}
