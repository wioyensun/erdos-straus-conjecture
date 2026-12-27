/* Stage 2: Native C (-O3, 16-thread) Mordell-840 Monster Hunter up to 200,000,000.
 *
 * Scans ALL Mordell-840 primes p <= 200,000,000 (residues {1, 121, 169, 289, 361, 529} mod 840),
 * computes exact minimal e_I (4abd = pe+1, e|a+b) and e_II (4abd = p+e, e|a+b),
 * builds histograms, and exports Top-15 global monsters + Top-10 e_II + Top-10 e_I
 * with reduced 128-bit verified (a, b, c, d) witnesses to stage2_monsters.json.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

#define N_MAX 200000000ULL
#define SIEVE_LIMIT 15000U
#define NUM_THREADS 16
#define E_MAX 2000
#define MAX_FACTORS 32
#define MAX_DIVS 65536
#define HIST_CAP 256
#define TOP_K_GLOBAL 15
#define TOP_K_SIDE 10

static const uint32_t MORDELL_840[6] = {1, 121, 169, 289, 361, 529};

static uint32_t small_primes[2000];
static int n_small_primes = 0;

static void init_small_primes(void) {
    uint8_t is_comp[SIEVE_LIMIT + 1];
    memset(is_comp, 0, sizeof(is_comp));
    for (uint32_t i = 2; i <= SIEVE_LIMIT; i++) {
        if (!is_comp[i]) {
            small_primes[n_small_primes++] = i;
            if ((uint64_t)i * i <= SIEVE_LIMIT) {
                for (uint32_t j = i * i; j <= SIEVE_LIMIT; j += i) {
                    is_comp[j] = 1;
                }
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

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

/* Deterministic Miller-Rabin for all uint64_t < 2^64 (bases for < 3.317e24) */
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
        for (uint64_t i = 0; i < r; i++) {
            y = (mulmod64(y, y, n) + c) % n;
        }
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

typedef struct {
    uint64_t p;
    int e;
} Factor;

static void factor_rec(uint64_t n, uint64_t *out, int *cnt) {
    if (n <= 1) return;
    if (is_prime64(n)) {
        out[(*cnt)++] = n;
        return;
    }
    uint64_t d = n;
    for (uint64_t c = 1; d == n; c++) {
        d = pollard_brent(n, c);
    }
    factor_rec(d, out, cnt);
    factor_rec(n / d, out, cnt);
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t va = *(const uint64_t *)a;
    uint64_t vb = *(const uint64_t *)b;
    return (va > vb) - (va < vb);
}

static int factor64(uint64_t n, Factor *facs) {
    uint64_t raw[64];
    int rcnt = 0;
    /* Fast trial division up to 1000 */
    for (int i = 0; i < n_small_primes && small_primes[i] <= 1000; i++) {
        uint64_t sp = small_primes[i];
        if (sp * sp > n) break;
        while (n % sp == 0) {
            raw[rcnt++] = sp;
            n /= sp;
        }
    }
    if (n > 1) {
        if (n < 1000000ULL) {
            /* Already prime because all divisors <= 1000 were removed */
            raw[rcnt++] = n;
        } else {
            factor_rec(n, raw, &rcnt);
        }
    }
    if (rcnt == 0) return 0;
    qsort(raw, (size_t)rcnt, sizeof(uint64_t), cmp_u64);
    int nfac = 0;
    for (int i = 0; i < rcnt; i++) {
        if (nfac > 0 && facs[nfac - 1].p == raw[i]) {
            facs[nfac - 1].e++;
        } else {
            facs[nfac].p = raw[i];
            facs[nfac].e = 1;
            nfac++;
        }
    }
    return nfac;
}

typedef struct {
    int e;
    uint64_t a, b, c, d;
} Witness;

typedef struct {
    uint64_t divs[MAX_DIVS];
    int head[E_MAX + 1];
    int next_node[MAX_DIVS];
} Scratch;

/* Find (a, b, c, d) with a*b*d == M and a+b == c*e. Returns 1 if found. */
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

    /* Fast bucket link-list mod e */
    for (int r = 0; r < e; r++) sc->head[r] = -1;
    for (int i = 0; i < nd; i++) {
        int r = (int)(sc->divs[i] % (uint64_t)e);
        sc->next_node[i] = sc->head[r];
        sc->head[r] = i;
    }

    /* Check complementary buckets r and (e - r) % e */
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
                    w->e = e;
                    w->a = a0;
                    w->b = b0;
                    w->d = q / b;
                    w->c = (a0 + b0) / (uint64_t)e;
                    return 1;
                }
            }
        }
    }
    return 0;
}

typedef struct {
    uint64_t p;
    int e_I;
    int e_II;
    int min_e;
    Witness w1;
    Witness w2;
} Monster;

typedef struct {
    int tid;
    uint64_t k_start;
    uint64_t k_end;
    uint64_t primes_seen;
    uint64_t unresolved;
    uint64_t t1_wins;
    uint64_t t2_wins;
    uint64_t ties;
    uint64_t hist_min[HIST_CAP];
    uint64_t hist_e1[HIST_CAP];
    uint64_t hist_e2[HIST_CAP];
    Monster top_global[TOP_K_GLOBAL];
    int n_global;
    Monster top_e2[TOP_K_SIDE];
    int n_e2;
    Monster top_e1[TOP_K_SIDE];
    int n_e1;
} ThreadData;

static void insert_top(Monster *arr, int *cnt, int cap, const Monster *m, int mode) {
    /* mode 0: min_e desc, 1: e_II desc, 2: e_I desc */
    int val = (mode == 0) ? m->min_e : ((mode == 1) ? m->e_II : m->e_I);
    if (*cnt == cap) {
        int last_val = (mode == 0) ? arr[cap - 1].min_e : ((mode == 1) ? arr[cap - 1].e_II : arr[cap - 1].e_I);
        if (val < last_val || (val == last_val && m->p >= arr[cap - 1].p)) return;
    }
    int pos = (*cnt < cap) ? (*cnt)++ : (cap - 1);
    arr[pos] = *m;
    while (pos > 0) {
        int cur_v = (mode == 0) ? arr[pos].min_e : ((mode == 1) ? arr[pos].e_II : arr[pos].e_I);
        int prev_v = (mode == 0) ? arr[pos - 1].min_e : ((mode == 1) ? arr[pos - 1].e_II : arr[pos - 1].e_I);
        if (cur_v > prev_v || (cur_v == prev_v && arr[pos].p < arr[pos - 1].p)) {
            Monster tmp = arr[pos];
            arr[pos] = arr[pos - 1];
            arr[pos - 1] = tmp;
            pos--;
        } else {
            break;
        }
    }
}

static void *worker(void *arg) {
    ThreadData *td = (ThreadData *)arg;
    Scratch *sc = (Scratch *)malloc(sizeof(Scratch));
    if (!sc) { fprintf(stderr, "OOM\n"); exit(1); }

    for (uint64_t k = td->k_start; k < td->k_end; k++) {
        uint64_t base = k * 840ULL;
        for (int ri = 0; ri < 6; ri++) {
            uint64_t p = base + MORDELL_840[ri];
            if (p <= 7 || p > N_MAX) continue;
            /* Quick trial sieve with small primes up to 100 before Miller-Rabin */
            int composite = 0;
            for (int si = 4; si < 25; si++) { /* skip 2,3,5,7 (already coprime via 840) */
                uint32_t sp = small_primes[si];
                if (p == sp) break;
                if (p % sp == 0) { composite = 1; break; }
            }
            if (composite) continue;
            if (!is_prime64(p)) continue;

            td->primes_seen++;
            Witness w1 = {0}, w2 = {0};
            int e1 = -1, e2 = -1;

            /* All Mordell-840 primes satisfy p % 4 == 1, so e = 3, 7, 11, ... */
            for (int e = 3; e <= E_MAX; e += 4) {
                uint64_t K_e = (p + (uint64_t)e) / 4ULL;
                if (find_pair_mod_e(K_e, e, sc, &w2)) {
                    e2 = e;
                    /* Exact reduced 128-bit verification */
                    if ((__uint128_t)4 * w2.a * w2.b * w2.d != (__uint128_t)p + (uint64_t)e ||
                        (w2.a + w2.b) % (uint64_t)e != 0) {
                        fprintf(stderr, "FATAL Type II check failed p=%llu e=%d\n",
                                (unsigned long long)p, e);
                        exit(2);
                    }
                    break;
                }
            }
            for (int e = 3; e <= E_MAX; e += 4) {
                uint64_t M_e = (p * (uint64_t)e + 1ULL) / 4ULL;
                if (find_pair_mod_e(M_e, e, sc, &w1)) {
                    e1 = e;
                    if ((__uint128_t)4 * w1.a * w1.b * w1.d != (__uint128_t)p * (uint64_t)e + 1ULL ||
                        (w1.a + w1.b) % (uint64_t)e != 0) {
                        fprintf(stderr, "FATAL Type I check failed p=%llu e=%d\n",
                                (unsigned long long)p, e);
                        exit(2);
                    }
                    break;
                }
            }

            if (e1 < 0 && e2 < 0) {
                td->unresolved++;
                fprintf(stderr, "UNRESOLVED p=%llu\n", (unsigned long long)p);
                continue;
            }
            int mn = (e1 < 0) ? e2 : ((e2 < 0) ? e1 : ((e1 < e2) ? e1 : e2));
            if (e1 > 0 && (e2 < 0 || e1 < e2)) td->t1_wins++;
            else if (e2 > 0 && (e1 < 0 || e2 < e1)) td->t2_wins++;
            else td->ties++;

            td->hist_min[mn < HIST_CAP ? mn : HIST_CAP - 1]++;
            if (e1 > 0) td->hist_e1[e1 < HIST_CAP ? e1 : HIST_CAP - 1]++;
            if (e2 > 0) td->hist_e2[e2 < HIST_CAP ? e2 : HIST_CAP - 1]++;

            Monster m = {p, e1, e2, mn, w1, w2};
            insert_top(td->top_global, &td->n_global, TOP_K_GLOBAL, &m, 0);
            if (e2 > 0) insert_top(td->top_e2, &td->n_e2, TOP_K_SIDE, &m, 1);
            if (e1 > 0) insert_top(td->top_e1, &td->n_e1, TOP_K_SIDE, &m, 2);
        }
    }

    free(sc);
    return NULL;
}

static void write_monster_json(FILE *fp, const Monster *m) {
    fprintf(fp,
        "    {\"p\": %llu, \"min_e\": %d, \"e_I\": %d, \"e_II\": %d, "
        "\"w1\": {\"e\": %d, \"a\": %llu, \"b\": %llu, \"c\": %llu, \"d\": %llu}, "
        "\"w2\": {\"e\": %d, \"a\": %llu, \"b\": %llu, \"c\": %llu, \"d\": %llu}}",
        (unsigned long long)m->p, m->min_e, m->e_I, m->e_II,
        m->w1.e, (unsigned long long)m->w1.a, (unsigned long long)m->w1.b,
        (unsigned long long)m->w1.c, (unsigned long long)m->w1.d,
        m->w2.e, (unsigned long long)m->w2.a, (unsigned long long)m->w2.b,
        (unsigned long long)m->w2.c, (unsigned long long)m->w2.d);
}

int main(void) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    init_small_primes();
    uint64_t total_k = (N_MAX / 840ULL) + 1ULL;
    uint64_t chunk = (total_k + NUM_THREADS - 1) / NUM_THREADS;

    pthread_t threads[NUM_THREADS];
    ThreadData *tds = (ThreadData *)calloc(NUM_THREADS, sizeof(ThreadData));
    for (int i = 0; i < NUM_THREADS; i++) {
        tds[i].tid = i;
        tds[i].k_start = (uint64_t)i * chunk;
        tds[i].k_end = ((uint64_t)(i + 1) * chunk < total_k) ? ((uint64_t)(i + 1) * chunk) : total_k;
        pthread_create(&threads[i], NULL, worker, &tds[i]);
    }
    for (int i = 0; i < NUM_THREADS; i++) pthread_join(threads[i], NULL);

    uint64_t total_primes = 0, total_unres = 0, t1_wins = 0, t2_wins = 0, ties = 0;
    uint64_t hist_min[HIST_CAP] = {0}, hist_e1[HIST_CAP] = {0}, hist_e2[HIST_CAP] = {0};
    Monster g_top[TOP_K_GLOBAL], e2_top[TOP_K_SIDE], e1_top[TOP_K_SIDE];
    int ng = 0, ne2 = 0, ne1 = 0;

    for (int i = 0; i < NUM_THREADS; i++) {
        total_primes += tds[i].primes_seen;
        total_unres += tds[i].unresolved;
        t1_wins += tds[i].t1_wins;
        t2_wins += tds[i].t2_wins;
        ties += tds[i].ties;
        for (int b = 0; b < HIST_CAP; b++) {
            hist_min[b] += tds[i].hist_min[b];
            hist_e1[b] += tds[i].hist_e1[b];
            hist_e2[b] += tds[i].hist_e2[b];
        }
        for (int j = 0; j < tds[i].n_global; j++) insert_top(g_top, &ng, TOP_K_GLOBAL, &tds[i].top_global[j], 0);
        for (int j = 0; j < tds[i].n_e2; j++) insert_top(e2_top, &ne2, TOP_K_SIDE, &tds[i].top_e2[j], 1);
        for (int j = 0; j < tds[i].n_e1; j++) insert_top(e1_top, &ne1, TOP_K_SIDE, &tds[i].top_e1[j], 2);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;

    printf("==========================================================================\n");
    printf("STAGE 2: NATIVE C (-O3, 16-THREAD) MORDELL-840 MONSTER HUNTER <= 2e8\n");
    printf("==========================================================================\n");
    printf("  Mordell-840 primes scanned: %llu in %.3f s (%.0f primes/s)\n",
           (unsigned long long)total_primes, elapsed, total_primes / elapsed);
    printf("  Unresolved: %llu | T1 wins: %llu (%.2f%%) | T2 wins: %llu (%.2f%%) | Ties: %llu (%.2f%%)\n",
           (unsigned long long)total_unres,
           (unsigned long long)t1_wins, 100.0 * t1_wins / total_primes,
           (unsigned long long)t2_wins, 100.0 * t2_wins / total_primes,
           (unsigned long long)ties, 100.0 * ties / total_primes);
    printf("  Top 15 GLOBAL MONSTERS (by min(e_I, e_II)):\n");
    for (int i = 0; i < ng; i++) {
        printf("    #%2d p=%10llu  min_e=%3d  (e_I=%3d, e_II=%3d)\n",
               i + 1, (unsigned long long)g_top[i].p, g_top[i].min_e, g_top[i].e_I, g_top[i].e_II);
    }
    printf("  Top 5 by e_II (saved by Type I):\n");
    for (int i = 0; i < 5 && i < ne2; i++) {
        printf("    #%2d p=%10llu  e_II=%3d  (e_I=%3d)\n",
               i + 1, (unsigned long long)e2_top[i].p, e2_top[i].e_II, e2_top[i].e_I);
    }
    printf("  Top 5 by e_I (saved by Type II):\n");
    for (int i = 0; i < 5 && i < ne1; i++) {
        printf("    #%2d p=%10llu  e_I=%3d   (e_II=%3d)\n",
               i + 1, (unsigned long long)e1_top[i].p, e1_top[i].e_I, e1_top[i].e_II);
    }

    FILE *fp = fopen("stage2_monsters.json", "w");
    if (!fp) { fprintf(stderr, "Cannot open output json\n"); return 1; }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"n_max\": %llu,\n", (unsigned long long)N_MAX);
    fprintf(fp, "  \"mordell_primes_scanned\": %llu,\n", (unsigned long long)total_primes);
    fprintf(fp, "  \"unresolved\": %llu,\n", (unsigned long long)total_unres);
    fprintf(fp, "  \"elapsed_s\": %.4f,\n", elapsed);
    fprintf(fp, "  \"primes_per_s\": %.2f,\n", total_primes / elapsed);
    fprintf(fp, "  \"t1_wins\": %llu,\n  \"t2_wins\": %llu,\n  \"ties\": %llu,\n",
            (unsigned long long)t1_wins, (unsigned long long)t2_wins, (unsigned long long)ties);

    fprintf(fp, "  \"hist_min\": {");
    int first = 1;
    for (int b = 0; b < HIST_CAP; b++) {
        if (hist_min[b] > 0) {
            fprintf(fp, "%s\"%d\": %llu", first ? "" : ", ", b, (unsigned long long)hist_min[b]);
            first = 0;
        }
    }
    fprintf(fp, "},\n");

    fprintf(fp, "  \"top_global\": [\n");
    for (int i = 0; i < ng; i++) {
        write_monster_json(fp, &g_top[i]);
        fprintf(fp, "%s\n", (i + 1 < ng) ? "," : "");
    }
    fprintf(fp, "  ],\n  \"top_e2\": [\n");
    for (int i = 0; i < ne2; i++) {
        write_monster_json(fp, &e2_top[i]);
        fprintf(fp, "%s\n", (i + 1 < ne2) ? "," : "");
    }
    fprintf(fp, "  ],\n  \"top_e1\": [\n");
    for (int i = 0; i < ne1; i++) {
        write_monster_json(fp, &e1_top[i]);
        fprintf(fp, "%s\n", (i + 1 < ne1) ? "," : "");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
    free(tds);
    return (total_unres == 0) ? 0 : 1;
}
