/* Stage 24 V4: NVIDIA L4 (Ada Lovelace sm_89) Optimized CUDA G_10 Hybrid 64/128-Bit Engine.
 * Upgrades over V3 (100% zero-diff mathematically equivalent):
 *   - V4-Opt 1: Contiguous 8-word thread tile + 9-word wraparound tail padding (zero inner branch/add).
 *   - V4-Opt 2: Parallel Salez-7 filter build + composite Sd batching + exact integer-ratio desc sort.
 *   - V4-Opt 3: Two-stage compacted cascade (first_n -> sq -> +56 -> atomic work-stealing tail).
 *   - V4-Opt 4: Overlapped CPU HostSolve during next GPU batch + canonical ascending-p TSV output.
 *   - S24_THREADS env var (default 16, max 32) + STAGE24_CUDA_SYNTAX_CHECK local type-check mode.
 *
 * Designed for:
 *   1. Cross-architecture (x86-64 C vs NVIDIA CUDA PTX) + hardware ECC independent
 *      audit at 10^20 (matching Stage 21 / Stage 23 bit-for-bit).
 *   2. Scaling to 10^21 two-wheel verification on Google Colab L4 with Drive-backed
 *      resumable sharding.
 *
 * Build on Google Colab L4 (Linux):
 *   nvcc -O3 -arch=sm_89 -std=c++17 -Xcompiler "-O3 -pthread -Wall" \
 *        stage24_l4_cuda.cu -o stage24_l4_cuda
 *
 * Local CPU emulation build (runs exact same U128 device kernel & helpers):
 *   g++ -x c++ -O3 -std=c++17 -DSTAGE24_CPU_EMULATE -Wall -Wextra -Werror \
 *       -pthread -static stage24_l4_cuda.cu -o stage24_cpu_emu.exe -lm
 *
 * CLI modes:
 *   --self-test
 *   --run <N_max_u128> <wheel_G9.bin> <m10> <max_kill_d> <n_sieve> <first_n>
 *         <q_pool> <q_cascade> <base_start> <base_end> <json_out> <tsv_out>
 */

#if !defined(_WIN32)
#  ifndef _FILE_OFFSET_BITS
#    define _FILE_OFFSET_BITS 64
#  endif
#  ifndef _POSIX_C_SOURCE
#    define _POSIX_C_SOURCE 200809L
#  endif
#endif

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

#if defined(_WIN32)
#  include <malloc.h>
#endif

#if !defined(STAGE24_CPU_EMULATE)
#  if defined(STAGE24_CUDA_SYNTAX_CHECK) && !defined(__CUDACC__)
#    define __global__
#    define __device__
#    define __host__
#    define __shared__ static
     struct _s24_dim3 { unsigned int x, y, z; };
     static const _s24_dim3 blockIdx = {0, 0, 0};
     static const _s24_dim3 threadIdx = {0, 0, 0};
     typedef int cudaError_t;
     static const cudaError_t cudaSuccess = 0;
     enum cudaMemcpyKind { cudaMemcpyHostToDevice = 1, cudaMemcpyDeviceToHost = 2 };
     struct cudaDeviceProp {
         char name[256];
         int major, minor, multiProcessorCount, ECCEnabled;
         size_t totalGlobalMem;
     };
     static inline const char *cudaGetErrorString(cudaError_t) { return ""; }
     static inline cudaError_t cudaGetDeviceProperties(cudaDeviceProp *, int) { return cudaSuccess; }
     template <typename T> static inline cudaError_t cudaMalloc(T **, size_t) { return cudaSuccess; }
     static inline cudaError_t cudaMemcpy(void *, const void *, size_t, cudaMemcpyKind) { return cudaSuccess; }
     static inline cudaError_t cudaMemset(void *, int, size_t) { return cudaSuccess; }
     static inline cudaError_t cudaFree(void *) { return cudaSuccess; }
     static inline cudaError_t cudaGetLastError(void) { return cudaSuccess; }
     static inline cudaError_t cudaDeviceSynchronize(void) { return cudaSuccess; }
     template <typename T> static inline T __ldg(const T *p) { return *p; }
     static inline void __syncthreads(void) {}
     static inline unsigned int atomicAdd(unsigned int *p, unsigned int v) { return *p += v; }
     static inline unsigned long long atomicAdd(unsigned long long *p, unsigned long long v) { return *p += v; }
     static inline unsigned int atomicExch(unsigned int *p, unsigned int v) { unsigned int o = *p; *p = v; return o; }
#    define S24_LAUNCH_KERNEL(grid, block, ...) sieve_g10_kernel(__VA_ARGS__)
#  else
#    include <cuda_runtime.h>
#    define S24_LAUNCH_KERNEL(grid, block, ...) sieve_g10_kernel<<<(grid), (block)>>>(__VA_ARGS__)
#  endif
#  define S24_HD __host__ __device__
#  define S24_DEV __device__
#  define CUDA_CHECK(call) do {                                                \
       cudaError_t _err = (call);                                              \
       if (_err != cudaSuccess) {                                              \
           fprintf(stderr, "CUDA ERROR %s:%d: %s\n",                           \
                   __FILE__, __LINE__, cudaGetErrorString(_err));              \
           exit(90);                                                           \
       }                                                                       \
   } while (0)
#else
#  define S24_HD
#  define S24_DEV
#endif

typedef __uint128_t u128;

#define WHEEL_MAGIC 0x4553573847380001ULL
#define DEFAULT_NUM_THREADS 16
#define MAX_HOST_THREADS 32
#define MAX_FILTER_Q 32768
#define MAX_PRIME_LIST 4096
#define E_MAX 4000
#define MAX_DIVS 16384
#define TOP_K 20

/* GPU kernel tile geometry: 1 block per lifted R_10 residue */
#define BLOCK_THREADS 256
#define WORDS_PER_THREAD 8
#define GPU_CHUNK_WORDS (BLOCK_THREADS * WORDS_PER_THREAD)   /* 2048 u32 words */
#define GPU_CHUNK_K ((uint64_t)GPU_CHUNK_WORDS * 32ULL)      /* 65,536 k / chunk */
#define PAT_PAD_WORDS (WORDS_PER_THREAD + 1)                 /* 9 wraparound tail words */
#define CASC_STAGE1_EXT 56                                   /* Phase 3A cascade prefix */
#define MAX_SIEVE_FILTERS 128
#define MAX_FIRST_N 64
#define MAX_CASC_SHARED 2048
#define CAND_BUF_CAP 1024
#define DEFAULT_RES_BATCH 250000ULL
#define DEFAULT_MAX_SURVIVORS 16000000ULL

/* ---------- Cross-Platform Helpers ---------- */

static inline int es_fseek64(FILE *fp, int64_t offset, int whence) {
#if defined(_WIN32)
    return _fseeki64(fp, (long long)offset, whence);
#else
    return fseeko(fp, (off_t)offset, whence);
#endif
}

static inline double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static int get_num_threads(void) {
    static int cached = 0;
    if (cached > 0) return cached;
    int nt = DEFAULT_NUM_THREADS;
    const char *env = getenv("S24_THREADS");
    if (env && env[0]) {
        int v = atoi(env);
        if (v >= 1 && v <= MAX_HOST_THREADS) nt = v;
        else if (v > MAX_HOST_THREADS) nt = MAX_HOST_THREADS;
    }
    cached = nt;
    return nt;
}

/* ---------- Portable Device-Safe 128-Bit Struct ---------- */

struct U128 {
    uint64_t lo;
    uint64_t hi;
};

S24_HD static inline U128 u128_make(uint64_t lo, uint64_t hi) {
    U128 r; r.lo = lo; r.hi = hi; return r;
}

S24_HD static inline int u128_cmp(U128 a, U128 b) {
    if (a.hi != b.hi) return (a.hi > b.hi) ? 1 : -1;
    if (a.lo != b.lo) return (a.lo > b.lo) ? 1 : -1;
    return 0;
}

S24_HD static inline int u128_eq(U128 a, U128 b) { return a.hi == b.hi && a.lo == b.lo; }
S24_HD static inline int u128_gt(U128 a, U128 b) { return u128_cmp(a, b) > 0; }
S24_HD static inline int u128_le(U128 a, U128 b) { return u128_cmp(a, b) <= 0; }

S24_HD static inline U128 u128_add(U128 a, U128 b) {
    uint64_t lo = a.lo + b.lo;
    uint64_t carry = (lo < a.lo) ? 1ULL : 0ULL;
    return u128_make(lo, a.hi + b.hi + carry);
}

S24_HD static inline U128 u128_sub(U128 a, U128 b) {
    uint64_t borrow = (a.lo < b.lo) ? 1ULL : 0ULL;
    return u128_make(a.lo - b.lo, a.hi - b.hi - borrow);
}

S24_HD static inline uint64_t umul64hi_u64(uint64_t a, uint64_t b) {
#if defined(__CUDA_ARCH__)
    return __umul64hi(a, b);
#else
    return (uint64_t)((((u128)a) * ((u128)b)) >> 64);
#endif
}

S24_HD static inline U128 u128_sq64(uint64_t s) {
    return u128_make(s * s, umul64hi_u64(s, s));
}

S24_HD static inline U128 u128_from_r0_k_G(uint64_t r0, uint64_t k, uint64_t G) {
    uint64_t plo = k * G;
    uint64_t phi = umul64hi_u64(k, G);
    uint64_t lo = plo + r0;
    uint64_t hi = phi + ((lo < plo) ? 1ULL : 0ULL);
    return u128_make(lo, hi);
}

S24_HD static inline uint64_t fast_mod64_dev(uint64_t x, uint64_t d, uint64_t mu) {
    uint64_t q = umul64hi_u64(x, mu);
    uint64_t r = x - q * d;
    if (r >= d) r -= d;
    if (r >= d) r -= d;
    return r;
}

S24_HD static inline uint32_t umul32hi_u32(uint32_t a, uint32_t b) {
#if defined(__CUDA_ARCH__)
    return __umulhi(a, b);
#else
    return (uint32_t)(((uint64_t)a * (uint64_t)b) >> 32);
#endif
}

S24_HD static inline uint32_t fast_mod32_dev(uint32_t x, uint32_t d, uint32_t mu32) {
    uint32_t q = umul32hi_u32(x, mu32);
    uint32_t r = x - q * d;
    if (r >= d) r -= d;
    if (r >= d) r -= d;
    return r;
}

S24_HD static inline uint32_t mod128_barrett_dev(U128 n, uint32_t q, uint64_t mu, uint32_t r2_64) {
    uint64_t q64 = (uint64_t)q;
    uint64_t r_lo = fast_mod64_dev(n.lo, q64, mu);
    if (n.hi == 0) return (uint32_t)r_lo;
    uint64_t r_hi = (n.hi < q64) ? n.hi : fast_mod64_dev(n.hi, q64, mu);
    return (uint32_t)fast_mod64_dev(r_hi * (uint64_t)r2_64 + r_lo, q64, mu);
}

/* Exact full-domain 128-bit perfect-square predicate (zero 128-bit division). */
S24_HD static inline int is_square128_dev(U128 n) {
    const uint64_t m64 = 0x0202021202030213ULL;
    if (!((m64 >> (n.lo & 63ULL)) & 1ULL)) return 0;
    if (n.hi == 0 && n.lo <= 1ULL) return 1;

    /* Fast integer QR pre-filters (mod 63 and mod 55) to avoid FP64 sqrt on L4 */
    {
        const uint64_t mu63 = 0x0410410410410410ULL;
        const uint64_t mask63 = 0x0402483012450293ULL;
        uint64_t r63 = fast_mod64_dev(n.lo, 63ULL, mu63);
        if (n.hi) {
            uint64_t rh63 = fast_mod64_dev(n.hi, 63ULL, mu63);
            r63 = fast_mod64_dev(rh63 * 16ULL + r63, 63ULL, mu63);
        }
        if (!((mask63 >> r63) & 1ULL)) return 0;

        const uint64_t mu55 = 0x04a7904a7904a790ULL;
        const uint64_t mask55 = 0x000230148611ca33ULL;
        uint64_t r55 = fast_mod64_dev(n.lo, 55ULL, mu55);
        if (n.hi) {
            uint64_t rh55 = fast_mod64_dev(n.hi, 55ULL, mu55);
            r55 = fast_mod64_dev(rh55 * 16ULL + r55, 55ULL, mu55);
        }
        if (!((mask55 >> r55) & 1ULL)) return 0;
    }

    /* Fast exact-seed path for n < 2^104 (covers all 10^20, 10^21, up to 2e31) */
    if (n.hi < (1ULL << 40)) {
        double dn = (double)n.hi * 18446744073709551616.0 + (double)n.lo;
        uint64_t s = (uint64_t)sqrt(dn);
        if (s == 0) s = 1;
        while (s > 0 && u128_gt(u128_sq64(s), n)) s--;
        while (s < UINT64_MAX && u128_le(u128_sq64(s + 1ULL), n)) s++;
        return u128_eq(u128_sq64(s), n);
    }

    /* Full 128-bit exact binary search fallback over [0, UINT64_MAX] */
    uint64_t lo = 1ULL << 52;
    uint64_t hi = UINT64_MAX;
    while (lo <= hi) {
        uint64_t mid = lo + ((hi - lo) >> 1);
        U128 sq = u128_sq64(mid);
        int c = u128_cmp(sq, n);
        if (c == 0) return 1;
        if (c < 0) {
            if (mid == UINT64_MAX) break;
            lo = mid + 1ULL;
        } else {
            hi = mid - 1ULL;
        }
    }
    return 0;
}

S24_HD static inline uint32_t funnelshift_r_u32(uint32_t v0, uint32_t v1, uint32_t boff) {
#if defined(__CUDA_ARCH__)
    return __funnelshift_r(v0, v1, boff);
#else
    return (boff == 0u) ? v0 : ((v0 >> boff) | (v1 << (32u - boff)));
#endif
}

S24_HD static inline uint32_t ctz32_dev(uint32_t x) {
#if defined(__CUDA_ARCH__)
    return (uint32_t)(__ffs(x) - 1);
#else
    return (uint32_t)__builtin_ctz(x);
#endif
}

/* Flat GPU-friendly filter descriptors */
struct GpuSieveFilter {
    uint32_t q;
    uint32_t invG;
    uint32_t pat_off;    /* offset into flat base_pat32 array */
    uint32_t step256;    /* BLOCK_THREADS % q */
    uint32_t step2048;   /* GPU_CHUNK_WORDS % q */
    uint32_t mu32;       /* floor(2^32 / q) */
    uint64_t mu;
};

struct GpuCascFilter {
    uint32_t q;
    uint32_t r2_64;      /* (2^64) mod q */
    uint32_t g_mod;      /* G mod q */
    uint32_t s_off;      /* offset into flat S byte array */
    uint64_t mu;
};

static inline U128 to_U128(u128 v) {
    return u128_make((uint64_t)v, (uint64_t)(v >> 64));
}

static inline u128 from_U128(U128 v) {
    return (((u128)v.hi) << 64) | (u128)v.lo;
}

/* ---------- Core Block Kernel Logic (Shared by CUDA & CPU Emulation) ---------- */

S24_HD static inline int is_trapped_cascade_range_dev(
    U128 n, uint64_t k, int c_begin, int c_end,
    const GpuCascFilter *casc_pf, const uint8_t *casc_S,
    const uint16_t *r0_casc, int n_r0_shared
) {
    if (k <= 1000000000000ULL) {
        for (int ci = c_begin; ci < c_end; ci++) {
            const GpuCascFilter cf = casc_pf[ci];
            uint32_t rem = (ci < n_r0_shared)
                ? (uint32_t)fast_mod64_dev(
                    (uint64_t)r0_casc[ci] + k * (uint64_t)cf.g_mod,
                    (uint64_t)cf.q, cf.mu)
                : mod128_barrett_dev(n, cf.q, cf.mu, cf.r2_64);
            if (casc_S[cf.s_off + rem]) return 1;
        }
    } else {
        for (int ci = c_begin; ci < c_end; ci++) {
            const GpuCascFilter cf = casc_pf[ci];
            uint32_t rem = mod128_barrett_dev(n, cf.q, cf.mu, cf.r2_64);
            if (casc_S[cf.s_off + rem]) return 1;
        }
    }
    return 0;
}

S24_HD static inline int check_candidate_cascade_dev(
    U128 n, uint64_t k, int first_n, int n_casc,
    const GpuCascFilter *casc_pf, const uint8_t *casc_S,
    const uint16_t *r0_casc, int n_r0_shared, uint64_t *sq_local
) {
    if (is_trapped_cascade_range_dev(n, k, 0, first_n, casc_pf, casc_S, r0_casc, n_r0_shared)) return 0;
    if (is_square128_dev(n)) {
        (*sq_local)++;
        return 0;
    }
    int mid_n = (first_n + CASC_STAGE1_EXT < n_casc) ? (first_n + CASC_STAGE1_EXT) : n_casc;
    if (is_trapped_cascade_range_dev(n, k, first_n, mid_n, casc_pf, casc_S, r0_casc, n_r0_shared)) return 0;
    if (mid_n < n_casc &&
        is_trapped_cascade_range_dev(n, k, mid_n, n_casc, casc_pf, casc_S, r0_casc, n_r0_shared)) return 0;
    return 1;
}

#if !defined(STAGE24_CPU_EMULATE)
__global__ void sieve_g10_kernel(
    const uint64_t * __restrict__ d_R10,
    uint64_t n_res,
    uint64_t G,
    U128 n_max,
    uint64_t q_casc,
    const GpuSieveFilter * __restrict__ d_sieve_pf,
    int n_sieve,
    const uint32_t * __restrict__ d_base_pat32,
    const GpuCascFilter * __restrict__ d_casc_pf,
    int n_casc,
    int first_n,
    const uint8_t * __restrict__ d_casc_S,
    U128 * __restrict__ d_survivors,
    unsigned long long * __restrict__ d_surv_idx,
    unsigned long long max_survivors,
    unsigned int * __restrict__ d_overflow,
    unsigned long long * __restrict__ d_raw_cands,
    unsigned long long * __restrict__ d_squares_skipped,
    unsigned long long * __restrict__ d_after_casc
) {
    uint64_t ri = (uint64_t)blockIdx.x;
    if (ri >= n_res) return;
    uint64_t r0 = d_R10[ri];
    if (u128_gt(u128_make(r0, 0ULL), n_max)) return;

    /* Exact total_k = floor((n_max - r0) / G) + 1 using portable U128 arithmetic */
    U128 diff = u128_sub(n_max, u128_make(r0, 0ULL));
    /* Safe for diff.hi < G (holds for all n_max < G * 2^64 ~ 1.5e33) */
    uint64_t total_k = 0;
    {
        unsigned __int128 d128 = (((unsigned __int128)diff.hi) << 64) | (unsigned __int128)diff.lo;
        total_k = (uint64_t)(d128 / (unsigned __int128)G) + 1ULL;
    }

    __shared__ uint32_t s_pos_chk[MAX_SIEVE_FILTERS];
    __shared__ uint32_t s_boff[MAX_SIEVE_FILTERS];
    __shared__ uint32_t s_q[MAX_SIEVE_FILTERS];
    __shared__ uint32_t s_pat_off[MAX_SIEVE_FILTERS];
    __shared__ uint32_t s_step2048[MAX_SIEVE_FILTERS];
    __shared__ uint32_t s_mu32[MAX_SIEVE_FILTERS];
    __shared__ uint16_t s_r0_casc[MAX_CASC_SHARED];
    __shared__ uint64_t s_cand_k[CAND_BUF_CAP];
    __shared__ uint16_t s_mid_idx[CAND_BUF_CAP];
    __shared__ unsigned int s_cand_cnt;
    __shared__ unsigned int s_mid_cnt;
    __shared__ unsigned int s_tail_cur;
    __shared__ unsigned long long s_blk_raw;
    __shared__ unsigned long long s_blk_sq;
    __shared__ unsigned long long s_blk_aft;

    int tid = (int)threadIdx.x;
    int n_r0_shared = (n_casc < MAX_CASC_SHARED) ? n_casc : MAX_CASC_SHARED;
    if (tid == 0) {
        s_cand_cnt = 0u;
        s_mid_cnt = 0u;
        s_tail_cur = 0u;
        s_blk_raw = 0ULL;
        s_blk_sq = 0ULL;
        s_blk_aft = 0ULL;
    }
    if (tid < n_sieve) {
        GpuSieveFilter sf = d_sieve_pf[tid];
        uint64_t r_mod = fast_mod64_dev(r0, (uint64_t)sf.q, sf.mu);
        uint32_t shift = (uint32_t)fast_mod64_dev(r_mod * (uint64_t)sf.invG, (uint64_t)sf.q, sf.mu);
        s_pos_chk[tid] = shift >> 5;
        s_boff[tid] = shift & 31u;
        s_q[tid] = sf.q;
        s_pat_off[tid] = sf.pat_off;
        s_step2048[tid] = sf.step2048;
        s_mu32[tid] = sf.mu32;
    }
    for (int ci = tid; ci < n_r0_shared; ci += BLOCK_THREADS) {
        GpuCascFilter cf = d_casc_pf[ci];
        s_r0_casc[ci] = (uint16_t)fast_mod64_dev(r0, (uint64_t)cf.q, cf.mu);
    }
    __syncthreads();

    uint64_t raw_local = 0ULL, sq_local = 0ULL, aft_local = 0ULL;
    U128 q_casc_u = u128_make(q_casc, 0ULL);

    for (uint64_t k0 = 0; k0 < total_k; k0 += GPU_CHUNK_K) {
        uint64_t chunk_word_base = k0 >> 5;
        uint32_t acc[WORDS_PER_THREAD];
        #pragma unroll
        for (int j = 0; j < WORDS_PER_THREAD; j++) acc[j] = 0u;

        /* Phase 1 (V4): Contiguous 8-word tile + 9-word wraparound tail (zero inner add/branch) */
        for (int fi = 0; fi < n_sieve; fi++) {
            uint32_t q = s_q[fi];
            uint32_t boff = s_boff[fi];
            uint32_t pos = fast_mod32_dev(s_pos_chk[fi] + (uint32_t)(tid * WORDS_PER_THREAD), q, s_mu32[fi]);
            const uint32_t *pat = d_base_pat32 + s_pat_off[fi] + pos;
            uint32_t w0 = __ldg(&pat[0]);
            #pragma unroll
            for (int j = 0; j < WORDS_PER_THREAD; j++) {
                uint32_t w1 = __ldg(&pat[j + 1]);
                acc[j] |= funnelshift_r_u32(w0, w1, boff);
                w0 = w1;
            }
        }

        /* Phase 2: Compact surviving k values into shared memory */
        #pragma unroll
        for (int j = 0; j < WORDS_PER_THREAD; j++) {
            uint64_t w_idx = chunk_word_base + (uint64_t)(tid * WORDS_PER_THREAD + j);
            uint64_t k_word = w_idx << 5;
            if (k_word >= total_k) break;
            uint32_t mask = acc[j];
            if (k_word + 32ULL > total_k) {
                uint32_t rem_bits = (uint32_t)(total_k - k_word);
                mask |= ~((1u << rem_bits) - 1u);
            }
            uint32_t alive = ~mask;
            while (alive) {
                uint32_t b = ctz32_dev(alive);
                alive &= (alive - 1u);
                uint64_t k = k_word + (uint64_t)b;
                uint32_t slot = atomicAdd(&s_cand_cnt, 1u);
                if (slot < CAND_BUF_CAP) {
                    s_cand_k[slot] = k;
                } else {
                    U128 n = u128_from_r0_k_G(r0, k, G);
                    if (!u128_le(n, q_casc_u) && !u128_gt(n, n_max)) {
                        raw_local++;
                        if (check_candidate_cascade_dev(n, k, first_n, n_casc,
                                                        d_casc_pf, d_casc_S,
                                                        s_r0_casc, n_r0_shared, &sq_local)) {
                            aft_local++;
                            unsigned long long gslot = atomicAdd(d_surv_idx, 1ULL);
                            if (gslot < max_survivors) {
                                d_survivors[gslot] = n;
                            } else {
                                atomicExch(d_overflow, 1u);
                            }
                        }
                    }
                }
            }
        }
        __syncthreads();

        /* Advance rolling base positions for next chunk */
        if (tid < n_sieve) {
            uint32_t p = s_pos_chk[tid] + s_step2048[tid];
            if (p >= s_q[tid]) p -= s_q[tid];
            s_pos_chk[tid] = p;
        }

        /* Phase 3 (V4): Two-stage compacted cascade + atomic work-stealing tail */
        uint32_t cnt = s_cand_cnt;
        int is_last = (k0 + GPU_CHUNK_K >= total_k);
        if (cnt >= 256u || (is_last && cnt > 0u)) {
            uint32_t n_proc = (cnt < CAND_BUF_CAP) ? cnt : CAND_BUF_CAP;
            int mid_n = (first_n + CASC_STAGE1_EXT < n_casc) ? (first_n + CASC_STAGE1_EXT) : n_casc;

            /* Phase 3A: range check -> [0, first_n) -> is_square128 -> [first_n, mid_n) */
            for (uint32_t idx = (uint32_t)tid; idx < n_proc; idx += BLOCK_THREADS) {
                uint64_t k = s_cand_k[idx];
                U128 n = u128_from_r0_k_G(r0, k, G);
                if (u128_le(n, q_casc_u) || u128_gt(n, n_max)) continue;
                raw_local++;
                if (is_trapped_cascade_range_dev(n, k, 0, first_n, d_casc_pf, d_casc_S,
                                                 s_r0_casc, n_r0_shared)) continue;
                if (is_square128_dev(n)) {
                    sq_local++;
                    continue;
                }
                if (is_trapped_cascade_range_dev(n, k, first_n, mid_n, d_casc_pf, d_casc_S,
                                                 s_r0_casc, n_r0_shared)) continue;
                if (mid_n >= n_casc) {
                    aft_local++;
                    unsigned long long gslot = atomicAdd(d_surv_idx, 1ULL);
                    if (gslot < max_survivors) {
                        d_survivors[gslot] = n;
                    } else {
                        atomicExch(d_overflow, 1u);
                    }
                } else {
                    uint32_t mslot = atomicAdd(&s_mid_cnt, 1u);
                    s_mid_idx[mslot] = (uint16_t)idx;
                }
            }
            __syncthreads();

            /* Phase 3B: Work-stealing tail over [mid_n, n_casc) for rare survivors */
            uint32_t m_tot = s_mid_cnt;
            if (m_tot > 0u) {
                for (;;) {
                    uint32_t m = atomicAdd(&s_tail_cur, 1u);
                    if (m >= m_tot) break;
                    uint64_t k = s_cand_k[s_mid_idx[m]];
                    U128 n = u128_from_r0_k_G(r0, k, G);
                    if (!is_trapped_cascade_range_dev(n, k, mid_n, n_casc, d_casc_pf, d_casc_S,
                                                      s_r0_casc, n_r0_shared)) {
                        aft_local++;
                        unsigned long long gslot = atomicAdd(d_surv_idx, 1ULL);
                        if (gslot < max_survivors) {
                            d_survivors[gslot] = n;
                        } else {
                            atomicExch(d_overflow, 1u);
                        }
                    }
                }
            }
            __syncthreads();
            if (tid == 0) {
                s_cand_cnt = 0u;
                s_mid_cnt = 0u;
                s_tail_cur = 0u;
            }
        }
        __syncthreads();
    }

    if (raw_local) atomicAdd(&s_blk_raw, (unsigned long long)raw_local);
    if (sq_local)  atomicAdd(&s_blk_sq,  (unsigned long long)sq_local);
    if (aft_local) atomicAdd(&s_blk_aft, (unsigned long long)aft_local);
    __syncthreads();
    if (tid == 0) {
        if (s_blk_raw) atomicAdd(d_raw_cands, s_blk_raw);
        if (s_blk_sq)  atomicAdd(d_squares_skipped, s_blk_sq);
        if (s_blk_aft) atomicAdd(d_after_casc, s_blk_aft);
    }
}
#endif /* !STAGE24_CPU_EMULATE */

/* ---------- Host Number Theory, Salez-7 & Witness Solver ---------- */

static uint64_t g_primes_list[MAX_PRIME_LIST];
static int g_nprimes = 0;
static uint8_t g_is_comp[MAX_FILTER_Q + 1];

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

static inline u128 addmod128(u128 a, u128 b, u128 m) {
    a %= m; b %= m;
    return (a >= m - b) ? (a - (m - b)) : (a + b);
}

static inline u128 mulmod128_ref(u128 a, u128 b, u128 m) {
    a %= m; b %= m;
    u128 res = 0;
    while (b > 0) {
        if (b & 1) res = addmod128(res, a, m);
        a = addmod128(a, a, m);
        b >>= 1;
    }
    return res;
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
    /* Fast exact 2-limb split for m < 2^84 (~1.93e25): covers p <= 10^22 and M_e <= 10^25.
     * Bounds: a_lo < 2^43 => a_lo*b < 2^127; a_hi < 2^41 => a_hi*b < 2^125; t1<<43 < 2^127. */
    if (m < (((u128)1) << 84)) {
        const u128 mask43 = (((u128)1) << 43) - 1;
        u128 a_lo = a & mask43;
        u128 a_hi = a >> 43;
        u128 t1 = (a_hi * b) % m;
        t1 = (t1 << 43) % m;
        u128 t2 = (a_lo * b) % m;
        return addmod128(t1, t2, m);
    }
    return mulmod128_ref(a, b, m);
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

static int is_prime128(u128 n) {
    if (n < 2) return 0;
    /* First 13 primes: provably deterministic below 3.317e24 (12 bases) and >10^25 (13 bases). */
    static const uint64_t bs[13] = {2,3,5,7,11,13,17,19,23,29,31,37,41};
    for (int i = 0; i < 13; i++) {
        if (n == (u128)bs[i]) return 1;
        if ((n % bs[i]) == 0) return 0;
    }
    u128 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 13; i++) {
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

struct Fac64 { uint64_t p; int e; };
struct Fac128 { u128 p; int e; };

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
        else { facs[nf].p = raw[i]; facs[nf].e = 1; nf++; }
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
        else { facs[nf].p = raw[i]; facs[nf].e = 1; nf++; }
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
                if (nd >= MAX_DIVS) {
                    fprintf(stderr, "FATAL: get_divisors64 overflow n=%llu (MAX_DIVS=%d)\n",
                            (unsigned long long)n, MAX_DIVS);
                    exit(96);
                }
                divs[nd++] = divs[j] * pp;
            }
        }
    }
    return nd;
}

static size_t alloc_divisors128(u128 n, u128 **out_divs) {
    Fac128 facs[64];
    int nf = factor128(n, facs);
    size_t total = 1;
    for (int i = 0; i < nf; i++) total *= (size_t)(facs[i].e + 1);
    u128 *divs = (u128 *)malloc((total > 0 ? total : 1) * sizeof(u128));
    if (!divs) {
        fprintf(stderr, "OOM alloc_divisors128 total=%zu\n", total);
        exit(97);
    }
    size_t nd = 1;
    divs[0] = 1;
    for (int i = 0; i < nf; i++) {
        size_t cur = nd;
        u128 pp = 1;
        for (int k = 1; k <= facs[i].e; k++) {
            pp *= facs[i].p;
            for (size_t j = 0; j < cur; j++) {
                divs[nd++] = divs[j] * pp;
            }
        }
    }
    *out_divs = divs;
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

typedef void (*MarkFn)(uint32_t rem, void *ctx);

static void build_salez7_filter_cb(uint32_t m, MarkFn mark, void *ctx) {
    mark(0, ctx);
    uint64_t *D1 = (uint64_t *)malloc(MAX_DIVS * sizeof(uint64_t));
    uint64_t *D2 = (uint64_t *)malloc(MAX_DIVS * sizeof(uint64_t));
    uint64_t Q[512];
    const uint32_t T[4] = {1, 2, 3, 6};
    uint32_t u = (uint32_t)gcd64(m, 3);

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

static void build_base_pattern32(uint32_t q, uint64_t G, const uint8_t *S, uint32_t *pat) {
    memset(pat, 0, (size_t)(q + PAT_PAD_WORDS) * sizeof(uint32_t));
    uint32_t g_mod = (uint32_t)(G % q);
    uint64_t total_bits = 32ULL * (uint64_t)q;
    uint32_t rem = 0;
    for (uint64_t u = 0; u < total_bits; u++) {
        if (S[rem]) pat[u >> 5] |= (1u << (u & 31u));
        rem += g_mod;
        if (rem >= q) rem -= q;
    }
    for (uint32_t r = 0; r < PAT_PAD_WORDS; r++) {
        pat[q + r] = pat[r % q];
    }
}

/* ---------- Exact Host Witness Solver ---------- */

struct Witness128 { int e; u128 a, b, c, d; };

static int find_pair_mod_e128(u128 M, int e, Witness128 *w) {
    u128 *divs = NULL;
    size_t nd = alloc_divisors128(M, &divs);
    int64_t head[E_MAX + 1];
    int64_t *nxt = (int64_t *)malloc((nd > 0 ? nd : 1) * sizeof(int64_t));
    if (!nxt) { free(divs); fprintf(stderr, "OOM nxt\n"); exit(97); }
    for (int r = 0; r < e; r++) head[r] = -1;
    for (size_t i = 0; i < nd; i++) {
        int r = (int)(divs[i] % (u128)e);
        nxt[i] = head[r];
        head[r] = (int64_t)i;
    }
    int found = 0;
    for (int r = 0; r <= e / 2 && !found; r++) {
        int64_t ia = head[r]; if (ia < 0) continue;
        int comp = (r == 0) ? 0 : (e - r);
        int64_t ib0 = head[comp]; if (ib0 < 0) continue;
        for (int64_t i = ia; i >= 0 && !found; i = nxt[i]) {
            u128 a = divs[i], q = M / a;
            int64_t sj = (r == comp) ? i : ib0;
            for (int64_t j = sj; j >= 0; j = nxt[j]) {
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
    free(divs); free(nxt);
    return found;
}

static int verify_witness128(u128 p, const Witness128 *w, int wtype) {
    if (p == 0 || w->e <= 0 || w->a == 0 || w->b == 0 || w->c == 0 || w->d == 0) return 0;
    if (w->a + w->b != w->c * (u128)w->e) return 0;
    u128 rhs = (wtype == 1) ? (p * (u128)w->e + 1) : (p + (u128)w->e);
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

/* ---------- Streaming G_9 -> G_10 Lifter ---------- */

struct MarkJob {
    const uint64_t *R;
    uint8_t *alive;
    size_t j0, j1;
    uint64_t d, mu;
    const uint8_t *Sd;
    uint64_t killed;
};

static void *mark_worker(void *arg) {
    MarkJob *job = (MarkJob *)arg;
    const uint64_t *R = job->R;
    uint8_t *alive = job->alive;
    const uint8_t *Sd = job->Sd;
    uint64_t d = job->d, mu = job->mu;
    uint64_t k = 0;
    for (size_t j = job->j0; j < job->j1; j++) {
        if (alive[j] && Sd[fast_mod64_dev(R[j], d, mu)]) {
            alive[j] = 0;
            k++;
        }
    }
    job->killed = k;
    return NULL;
}

struct LiftedSlice {
    uint64_t G9, G10;
    uint32_t m9, m10;
    int nR9_total, b_start, b_end;
    size_t nR10_init, nR10_final;
    uint64_t cum_killed;
    int n_comp_divs;
    double lift_s;
    uint64_t *R10;
};

static LiftedSlice load_and_lift_g10_slice(const char *wpath, int req_start, int req_end,
                                           uint32_t m10, uint64_t max_kill_d) {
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

    uint64_t divs[2048];
    int nd = get_divisors64(G10 / 24ULL, divs);
    uint64_t comp_d[1024];
    int n_comp = 0;
    for (int i = 0; i < nd; i++) {
        uint64_t d = divs[i];
        if (d > m10 && (d % m10) == 0 && d <= max_kill_d) comp_d[n_comp++] = d;
    }
    qsort(comp_d, (size_t)n_comp, sizeof(uint64_t), cmp_u64);

    size_t cur_n = n_init;
    uint64_t cum_killed = 0;
    const uint64_t thresholds[4] = {10000ULL, 100000ULL, 1000000ULL, 10000000ULL};
    int next_th = 0;
    while (next_th < 4 && thresholds[next_th] >= max_kill_d) next_th++;

    struct SdBatchShared {
        const uint64_t *comp_d;
        uint8_t **Sd_arr;
        int di0, count;
        int next_bi;
    };
    auto sd_build_worker = [](void *arg) -> void * {
        SdBatchShared *bs = (SdBatchShared *)arg;
        for (;;) {
            int bi = __atomic_fetch_add(&bs->next_bi, 1, __ATOMIC_RELAXED);
            if (bi >= bs->count) break;
            uint64_t d = bs->comp_d[bs->di0 + bi];
            uint8_t *Sd = (uint8_t *)malloc((size_t)d);
            if (!Sd) { fprintf(stderr, "OOM Sd d=%llu\n", (unsigned long long)d); exit(4); }
            build_salez7_filter((uint32_t)d, Sd);
            bs->Sd_arr[bi] = Sd;
        }
        return NULL;
    };

    int nth = get_num_threads();
    for (int di = 0; di < n_comp; ) {
        while (next_th < 4 && comp_d[di] > thresholds[next_th]) {
            size_t w = 0;
            for (size_t j = 0; j < cur_n; j++) if (alive[j]) R[w++] = R[j];
            cur_n = w;
            memset(alive, 1, cur_n);
            next_th++;
        }
        int b_end = di;
        size_t b_bytes = 0;
        while (b_end < n_comp && (b_end - di) < 16) {
            if (next_th < 4 && comp_d[b_end] > thresholds[next_th]) break;
            size_t need = (size_t)comp_d[b_end];
            if (b_end > di && b_bytes + need > 64ULL * 1024ULL * 1024ULL) break;
            b_bytes += need;
            b_end++;
        }
        int b_len = b_end - di;
        uint8_t *Sd_arr[16];
        memset(Sd_arr, 0, sizeof(Sd_arr));
        if (b_len > 1 && nth > 1) {
            SdBatchShared bs = {comp_d, Sd_arr, di, b_len, 0};
            pthread_t bths[MAX_HOST_THREADS];
            int bnth = (nth < b_len) ? nth : b_len;
            for (int t = 0; t < bnth; t++) pthread_create(&bths[t], NULL, sd_build_worker, &bs);
            for (int t = 0; t < bnth; t++) pthread_join(bths[t], NULL);
        } else {
            uint64_t d = comp_d[di];
            Sd_arr[0] = (uint8_t *)malloc((size_t)d);
            if (!Sd_arr[0]) { fprintf(stderr, "OOM Sd d=%llu\n", (unsigned long long)d); exit(4); }
            build_salez7_filter((uint32_t)d, Sd_arr[0]);
        }
        for (int bi = 0; bi < b_len; bi++) {
            uint64_t d = comp_d[di + bi];
            uint8_t *Sd = Sd_arr[bi];
            uint64_t mu = barrett_mu(d);
            pthread_t ths[MAX_HOST_THREADS];
            MarkJob jobs[MAX_HOST_THREADS];
            size_t chunk = (cur_n + (size_t)nth - 1) / (size_t)nth;
            for (int t = 0; t < nth; t++) {
                size_t j0 = (size_t)t * chunk;
                size_t j1 = j0 + chunk;
                if (j0 > cur_n) j0 = cur_n;
                if (j1 > cur_n) j1 = cur_n;
                jobs[t].R = R; jobs[t].alive = alive; jobs[t].j0 = j0; jobs[t].j1 = j1;
                jobs[t].d = d; jobs[t].mu = mu; jobs[t].Sd = Sd; jobs[t].killed = 0;
                pthread_create(&ths[t], NULL, mark_worker, &jobs[t]);
            }
            for (int t = 0; t < nth; t++) {
                pthread_join(ths[t], NULL);
                cum_killed += jobs[t].killed;
            }
            free(Sd);
        }
        di = b_end;
    }

    size_t w = 0;
    for (size_t j = 0; j < cur_n; j++) if (alive[j]) R[w++] = R[j];
    cur_n = w;
    free(alive);

    out.G9 = G9; out.G10 = G10; out.m9 = m9; out.nR9_total = nR9;
    out.b_start = b0; out.b_end = b1;
    out.nR10_init = n_init; out.nR10_final = cur_n;
    out.cum_killed = cum_killed; out.n_comp_divs = n_comp;
    out.lift_s = now_sec() - t0;
    out.R10 = R;
    return out;
}

/* ---------- Flat Filter Pool Builder ---------- */

struct HostFilter {
    uint32_t q;
    uint32_t killed_cnt;
    uint32_t invG;
    uint32_t r2_64;
    uint32_t g_mod;
    uint64_t mu;
    uint8_t *S;
    double density;
};

static int cmp_hf_desc_det(const void *a, const void *b) {
    const HostFilter *x = (const HostFilter *)a;
    const HostFilter *y = (const HostFilter *)b;
    uint64_t lhs = (uint64_t)y->killed_cnt * (uint64_t)x->q;
    uint64_t rhs = (uint64_t)x->killed_cnt * (uint64_t)y->q;
    if (lhs != rhs) return (lhs > rhs) ? 1 : -1;
    return (x->q > y->q) - (x->q < y->q);
}

static int cmp_hf_q_asc(const void *a, const void *b) {
    const HostFilter *x = (const HostFilter *)a, *y = (const HostFilter *)b;
    return (x->q > y->q) - (x->q < y->q);
}

struct FlatFilters {
    GpuSieveFilter *sieve_pf;
    int n_sieve;
    uint32_t *base_pat32;
    size_t total_pat32;
    GpuCascFilter *casc_pf;
    int n_casc;
    int first_n;
    uint8_t *casc_S;
    size_t total_casc_S;
    double est_surv_A;
    /* Retained host copies for parity check */
    HostFilter *sieve_host;
};

static FlatFilters build_flat_filters(uint64_t G, int n_sieve, int first_n,
                                      uint32_t q_pool, uint32_t q_casc) {
    if (q_casc > MAX_FILTER_Q || q_pool > q_casc) {
        fprintf(stderr, "Invalid filter bounds: q_pool=%u q_casc=%u (MAX_FILTER_Q=%u)\n",
                q_pool, q_casc, (unsigned)MAX_FILTER_Q);
        exit(2);
    }
    uint32_t *cand_q = (uint32_t *)malloc(MAX_PRIME_LIST * sizeof(uint32_t));
    int n_cand_q = 0;
    for (int pi = 0; pi < g_nprimes && g_primes_list[pi] <= q_casc; pi++) {
        uint32_t q = (uint32_t)g_primes_list[pi];
        if (q <= 3 || (G % q) == 0) continue;
        cand_q[n_cand_q++] = q;
    }
    HostFilter *all_hf = (HostFilter *)malloc((size_t)(n_cand_q > 0 ? n_cand_q : 1) * sizeof(HostFilter));
    struct FilterBuildShared {
        const uint32_t *cand_q;
        int n_cand_q;
        uint64_t G;
        HostFilter *all_hf;
        int next_i;
    };
    auto filter_build_worker = [](void *arg) -> void * {
        FilterBuildShared *fs = (FilterBuildShared *)arg;
        for (;;) {
            int i = __atomic_fetch_add(&fs->next_i, 1, __ATOMIC_RELAXED);
            if (i >= fs->n_cand_q) break;
            uint32_t q = fs->cand_q[i];
            uint8_t *Sq = (uint8_t *)malloc(q);
            if (!Sq) { fprintf(stderr, "OOM Sq q=%u\n", q); exit(4); }
            build_salez7_filter(q, Sq);
            uint32_t cnt = 0; for (uint32_t r = 0; r < q; r++) cnt += Sq[r];
            HostFilter hf;
            hf.q = q;
            hf.killed_cnt = cnt;
            hf.invG = (uint32_t)modinv_u64(fs->G % q, q);
            hf.r2_64 = (uint32_t)((((u128)1) << 64) % (u128)q);
            hf.g_mod = (uint32_t)(fs->G % q);
            hf.mu = barrett_mu(q);
            hf.S = Sq;
            hf.density = (double)cnt / (double)q;
            fs->all_hf[i] = hf;
        }
        return NULL;
    };
    int fnth = get_num_threads();
    if (fnth > n_cand_q) fnth = (n_cand_q > 0 ? n_cand_q : 1);
    FilterBuildShared fbs = {cand_q, n_cand_q, G, all_hf, 0};
    pthread_t fths[MAX_HOST_THREADS];
    for (int t = 0; t < fnth; t++) pthread_create(&fths[t], NULL, filter_build_worker, &fbs);
    for (int t = 0; t < fnth; t++) pthread_join(fths[t], NULL);
    free(cand_q);

    HostFilter *pool = (HostFilter *)malloc(MAX_PRIME_LIST * sizeof(HostFilter));
    HostFilter *gt_pool = (HostFilter *)malloc(MAX_PRIME_LIST * sizeof(HostFilter));
    int n_pool = 0, n_gt = 0;
    for (int i = 0; i < n_cand_q; i++) {
        if (all_hf[i].q <= q_pool) pool[n_pool++] = all_hf[i];
        else gt_pool[n_gt++] = all_hf[i];
    }
    free(all_hf);
    qsort(pool, (size_t)n_pool, sizeof(HostFilter), cmp_hf_desc_det);
    if (n_sieve > n_pool) n_sieve = n_pool;
    if (n_sieve < 0) n_sieve = 0;
    if (n_sieve > MAX_SIEVE_FILTERS) {
        fprintf(stderr, "n_sieve=%d exceeds MAX_SIEVE_FILTERS=%d\n", n_sieve, MAX_SIEVE_FILTERS);
        exit(2);
    }

    FlatFilters ff;
    memset(&ff, 0, sizeof(ff));
    ff.n_sieve = n_sieve;
    ff.sieve_host = (HostFilter *)malloc((size_t)(n_sieve > 0 ? n_sieve : 1) * sizeof(HostFilter));
    ff.sieve_pf = (GpuSieveFilter *)malloc((size_t)(n_sieve > 0 ? n_sieve : 1) * sizeof(GpuSieveFilter));
    ff.est_surv_A = 1.0;

    for (int i = 0; i < n_sieve; i++) {
        ff.sieve_host[i] = pool[i];
        ff.est_surv_A *= (1.0 - pool[i].density);
    }
    qsort(ff.sieve_host, (size_t)n_sieve, sizeof(HostFilter), cmp_hf_q_asc);

    size_t pat_words = 0;
    for (int i = 0; i < n_sieve; i++) pat_words += (size_t)(ff.sieve_host[i].q + PAT_PAD_WORDS);
    ff.base_pat32 = (uint32_t *)malloc((pat_words > 0 ? pat_words : 1) * sizeof(uint32_t));
    ff.total_pat32 = pat_words;
    size_t off = 0;
    for (int i = 0; i < n_sieve; i++) {
        uint32_t q = ff.sieve_host[i].q;
        build_base_pattern32(q, G, ff.sieve_host[i].S, ff.base_pat32 + off);
        ff.sieve_pf[i].q = q;
        ff.sieve_pf[i].invG = ff.sieve_host[i].invG;
        ff.sieve_pf[i].pat_off = (uint32_t)off;
        ff.sieve_pf[i].step256 = (uint32_t)(BLOCK_THREADS % q);
        ff.sieve_pf[i].step2048 = (uint32_t)(GPU_CHUNK_WORDS % q);
        ff.sieve_pf[i].mu32 = (uint32_t)((1ULL << 32) / (uint64_t)q);
        ff.sieve_pf[i].mu = ff.sieve_host[i].mu;
        off += (size_t)(q + PAT_PAD_WORDS);
    }

    int n_casc = (n_pool - n_sieve) + n_gt;
    if (first_n > n_casc) first_n = n_casc;
    if (first_n > MAX_FIRST_N) first_n = MAX_FIRST_N;
    if (first_n < 0) first_n = 0;

    HostFilter *casc_host = (HostFilter *)malloc((size_t)(n_casc > 0 ? n_casc : 1) * sizeof(HostFilter));
    int ci = 0;
    for (int i = n_sieve; i < n_pool; i++) casc_host[ci++] = pool[i];
    for (int i = 0; i < n_gt; i++) casc_host[ci++] = gt_pool[i];
    free(pool); free(gt_pool);
    /* Preserve exact V3 first_n prefix; sort ALL remaining Stage B filters by exact descending density ratio */
    if (n_casc > first_n) {
        qsort(casc_host + first_n, (size_t)(n_casc - first_n), sizeof(HostFilter), cmp_hf_desc_det);
    }
    ff.n_casc = n_casc;
    ff.first_n = first_n;
    ff.casc_pf = (GpuCascFilter *)malloc((size_t)(n_casc > 0 ? n_casc : 1) * sizeof(GpuCascFilter));

    size_t s_bytes = 0;
    for (int i = 0; i < n_casc; i++) s_bytes += (size_t)casc_host[i].q;
    ff.casc_S = (uint8_t *)malloc(s_bytes > 0 ? s_bytes : 1);
    ff.total_casc_S = s_bytes;
    size_t soff = 0;
    for (int i = 0; i < n_casc; i++) {
        memcpy(ff.casc_S + soff, casc_host[i].S, casc_host[i].q);
        ff.casc_pf[i].q = casc_host[i].q;
        ff.casc_pf[i].r2_64 = casc_host[i].r2_64;
        ff.casc_pf[i].g_mod = casc_host[i].g_mod;
        ff.casc_pf[i].s_off = (uint32_t)soff;
        ff.casc_pf[i].mu = casc_host[i].mu;
        soff += (size_t)casc_host[i].q;
        free(casc_host[i].S);
    }
    free(casc_host);
    return ff;
}

static void free_flat_filters(FlatFilters *ff) {
    for (int i = 0; i < ff->n_sieve; i++) free(ff->sieve_host[i].S);
    free(ff->sieve_host);
    free(ff->sieve_pf);
    free(ff->base_pat32);
    free(ff->casc_pf);
    free(ff->casc_S);
}

/* ---------- Comprehensive Startup Self-Tests ---------- */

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

static int verify_u128_device_helpers(void) {
    /* 1. fast_mod64_dev 10,000 cases */
    uint64_t s = 0x9E3779B97F4A7C15ULL;
    for (int i = 0; i < 10000; i++) {
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        uint64_t d = (i == 0) ? 2 : (i == 1) ? 47 : (i == 2) ? 49930309ULL : (2ULL + (s % 50000000ULL));
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        uint64_t x = (i == 0) ? UINT64_MAX : (i == 1) ? 37705372144439ULL : s;
        if (fast_mod64_dev(x, d, barrett_mu(d)) != (x % d)) {
            fprintf(stderr, "FAST_MOD64 FAIL i=%d\n", i); return 0;
        }
    }
    /* 1b. fast_mod32_dev 10,000 cases + UINT32_MAX boundary */
    for (int i = 0; i < 10000; i++) {
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        uint32_t d = (i == 0) ? 2u : (i == 1) ? 5u : (i == 2) ? 799u : (2u + (uint32_t)(s % 10000ULL));
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        uint32_t x = (i < 3) ? UINT32_MAX : (i == 3) ? 0u : (uint32_t)(s & 0xFFFFFFFFULL);
        uint32_t mu32 = (uint32_t)((1ULL << 32) / (uint64_t)d);
        if (fast_mod32_dev(x, d, mu32) != (x % d)) {
            fprintf(stderr, "FAST_MOD32 FAIL i=%d x=%u d=%u\n", i, x, d); return 0;
        }
    }
    /* 2. mod128_barrett_dev + fast_k_mod 10,000 cases */
    uint64_t G_test = 86357465234040ULL;
    for (int i = 0; i < 10000; i++) {
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        uint32_t q = (uint32_t)g_primes_list[2 + (s % 1000)];
        if (q > 8000) q = 7919;
        uint64_t mu = barrett_mu(q);
        uint32_t r2 = (uint32_t)((((u128)1) << 64) % (u128)q);
        uint32_t gmod = (uint32_t)(G_test % q);
        uint64_t hi = (i % 4 == 0) ? 0 : (i % 4 == 1) ? 1 : (i % 4 == 2) ? 5 : 123456ULL;
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        uint64_t lo = (i == 0) ? 0 : (i == 1) ? UINT64_MAX : s;
        U128 n = u128_make(lo, hi);
        if (mod128_barrett_dev(n, q, mu, r2) != (uint32_t)(from_U128(n) % (u128)q)) {
            fprintf(stderr, "MOD128_BARRETT FAIL i=%d q=%u\n", i, q); return 0;
        }
        uint64_t r0 = lo % G_test;
        uint64_t k = (i % 3 == 0) ? 0ULL : (i % 3 == 1) ? 1000000000000ULL : (s % 2000000ULL);
        U128 nk = u128_from_r0_k_G(r0, k, G_test);
        if (from_U128(nk) != ((u128)r0 + (u128)k * (u128)G_test)) {
            fprintf(stderr, "U128_FROM_R0_K_G FAIL i=%d\n", i); return 0;
        }
        uint32_t r0_f = (uint32_t)fast_mod64_dev(r0, q, mu);
        uint32_t got_k = (uint32_t)fast_mod64_dev((uint64_t)r0_f + k * (uint64_t)gmod, q, mu);
        if (got_k != (uint32_t)(from_U128(nk) % (u128)q)) {
            fprintf(stderr, "FAST_K_MOD FAIL i=%d\n", i); return 0;
        }
    }
    /* 3. is_square128_dev across 2^64, 10^20, 10^21, 10^22, 2^104, 2^126, UINT64_MAX^2 */
    static const uint64_t roots[] = {
        0ULL, 1ULL, 2ULL, 3ULL, 9999999999ULL, 10000000000ULL,
        31622776601ULL, 31622776602ULL, 100000000000ULL,
        (1ULL << 32) - 1ULL, (1ULL << 32), (1ULL << 32) + 1ULL,
        (1ULL << 51) + 777ULL, (1ULL << 52) - 1ULL, (1ULL << 52), (1ULL << 52) + 1ULL,
        (1ULL << 63) + 987654321ULL, UINT64_MAX
    };
    for (size_t i = 0; i < sizeof(roots) / sizeof(roots[0]); i++) {
        uint64_t r = roots[i];
        U128 sq = u128_sq64(r);
        if (!is_square128_dev(sq)) { fprintf(stderr, "IS_SQ FAIL root idx=%zu\n", i); return 0; }
        if (r > 1 && is_square128_dev(u128_sub(sq, u128_make(1ULL, 0ULL)))) {
            fprintf(stderr, "IS_SQ-1 FALSE POS idx=%zu\n", i); return 0;
        }
        if (r > 0 && !(sq.hi == UINT64_MAX && sq.lo == UINT64_MAX) &&
            is_square128_dev(u128_add(sq, u128_make(1ULL, 0ULL)))) {
            fprintf(stderr, "IS_SQ+1 FALSE POS idx=%zu\n", i); return 0;
        }
    }
    for (int i = 0; i < 10000; i++) {
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        uint64_t r = (i < 5000) ? (s & ((1ULL << 52) - 1ULL)) : s;
        U128 sq = u128_sq64(r);
        if (!is_square128_dev(sq)) return 0;
        if (r > 1 && is_square128_dev(u128_sub(sq, u128_make(1ULL, 0ULL)))) return 0;
    }
    /* 4. Host 128-bit primality, 2^84 mulmod128, >16384-divisor & 10^21 ES witness checks */
    for (int i = 0; i < 10000; i++) {
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        uint64_t m_hi = (i == 0) ? ((1ULL << 20) - 1ULL)
                      : (i < 5000) ? (1ULL + (s & 15ULL))
                      : (16ULL + (s & ((1ULL << 20) - 17ULL)));
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        u128 m = (((u128)m_hi) << 64) | (u128)(s | 1ULL);
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        u128 a = ((((u128)(s & ((1ULL << 20) - 1ULL))) << 64) | (u128)(s ^ 0xA5A5A5A55A5A5A5AULL)) % m;
        s = s * 6364136223846793005ULL + 1442695040888963407ULL;
        u128 b = ((((u128)(s & ((1ULL << 20) - 1ULL))) << 64) | (u128)(s ^ 0x5A5A5A5AA5A5A5A5ULL)) % m;
        if (mulmod128(a, b, m) != mulmod128_ref(a, b, m)) {
            fprintf(stderr, "MULMOD128 FAIL i=%d\n", i); return 0;
        }
    }
    u128 p64 = ((u128)1 << 64) - 59;
    u128 p65 = ((u128)1 << 64) + 13;
    if (!is_prime128(p64) || !is_prime128(p65) || is_prime128(p64 * p65)) return 0;
    /* Highly composite test with 53,760 > 16,384 divisors */
    u128 hc = (u128)64 * 81 * 125 * 49 * 11 * 13 * 17 * 19 * 23 * 29 * 31;
    u128 *hc_divs = NULL;
    size_t hc_nd = alloc_divisors128(hc, &hc_divs);
    free(hc_divs);
    if (hc_nd != 53760ULL) { fprintf(stderr, "ALLOC_DIVS128 FAIL got=%zu\n", hc_nd); return 0; }
    /* 10^21-scale Mordell-hard prime (p % 840 == 1) witness solve + verification */
    u128 p21 = parse_u128("1000000000000000000000");
    p21 = (p21 / (u128)840) * (u128)840 + (u128)1;
    while (!is_prime128(p21)) p21 -= (u128)840;
    Witness128 w21; int wt21 = 0;
    if (!solve_es_prime128(p21, &w21, &wt21) || !verify_witness128(p21, &w21, wt21)) {
        fprintf(stderr, "SOLVE_1E21_PRIME FAIL\n"); return 0;
    }
    return 1;
}

static int verify_pat32_funnelshift_parity(uint64_t G, const uint64_t *R_slice, size_t n_slice,
                                           const FlatFilters *ff) {
    uint32_t bits[GPU_CHUNK_WORDS];
    uint32_t ref[GPU_CHUNK_WORDS];
    size_t step = (n_slice > 50) ? (n_slice / 50) : 1;
    int checked = 0;
    for (size_t ri = 0; ri < n_slice && checked < 50; ri += step, checked++) {
        uint64_t r0 = R_slice[ri];
        for (int chk = 0; chk < 2; chk++) {
            uint64_t k_base = (uint64_t)chk * GPU_CHUNK_K;
            uint64_t word_base = k_base >> 5;
            memset(bits, 0, sizeof(bits));
            for (int fi = 0; fi < ff->n_sieve; fi++) {
                const GpuSieveFilter sf = ff->sieve_pf[fi];
                uint64_t r_mod = fast_mod64_dev(r0, (uint64_t)sf.q, sf.mu);
                uint32_t shift = (uint32_t)fast_mod64_dev(r_mod * (uint64_t)sf.invG, (uint64_t)sf.q, sf.mu);
                uint32_t woff = shift >> 5;
                uint32_t boff = shift & 31u;
                const uint32_t *pat = ff->base_pat32 + sf.pat_off;
                for (int tid = 0; tid < BLOCK_THREADS; tid++) {
                    uint32_t pos = fast_mod32_dev((uint32_t)((word_base + (uint64_t)woff + (uint64_t)(tid * WORDS_PER_THREAD)) % (uint64_t)sf.q), sf.q, sf.mu32);
                    const uint32_t *pp = pat + pos;
                    uint32_t w0 = pp[0];
                    for (int j = 0; j < WORDS_PER_THREAD; j++) {
                        uint32_t w1 = pp[j + 1];
                        bits[tid * WORDS_PER_THREAD + j] |= funnelshift_r_u32(w0, w1, boff);
                        w0 = w1;
                    }
                }
            }
            memset(ref, 0, sizeof(ref));
            for (int fi = 0; fi < ff->n_sieve; fi++) {
                uint32_t q = ff->sieve_host[fi].q;
                const uint8_t *S = ff->sieve_host[fi].S;
                uint32_t gmod = (uint32_t)(G % q);
                uint32_t rem = (uint32_t)(((uint64_t)(r0 % q) + ((k_base % q) * gmod)) % q);
                for (uint64_t k = 0; k < GPU_CHUNK_K; k++) {
                    if (S[rem]) ref[k >> 5] |= (1u << (k & 31u));
                    rem += gmod;
                    if (rem >= q) rem -= q;
                }
            }
            if (memcmp(bits, ref, sizeof(bits)) != 0) {
                fprintf(stderr, "PAT32 FUNNELSHIFT PARITY FAIL at ri=%zu chk=%d\n", ri, chk);
                return 0;
            }
        }
    }
    printf("  32-bit funnel-shift Word-OR parity self-test: %d/%d residues (x2 chunks) EXACT!\n", checked, checked);
    return 1;
}

/* ---------- Host Multithreaded Witness Solver Over Surviving Candidates ---------- */

struct SurvRec { u128 p; int min_e; int type; Witness128 w; };

static int cmp_surv_p_asc(const void *a, const void *b) {
    u128 x = ((const SurvRec *)a)->p;
    u128 y = ((const SurvRec *)b)->p;
    return (x > y) - (x < y);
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

struct SolveShared {
    const U128 *cands;
    size_t n_cands;
    size_t next_idx;
};

struct SolveWorkerArg {
    SolveShared *sh;
    uint64_t primes_solved, gt64_primes, unresolved;
    SurvRec top[TOP_K];
    int n_top;
    SurvRec *all_wits;
    size_t n_all_wits, cap_all_wits;
};

static void *solve_worker(void *arg) {
    SolveWorkerArg *wa = (SolveWorkerArg *)arg;
    SolveShared *sh = wa->sh;
    for (;;) {
        size_t i = __atomic_fetch_add(&sh->next_idx, 1, __ATOMIC_RELAXED);
        if (i >= sh->n_cands) break;
        u128 n = from_U128(sh->cands[i]);
        if (!is_prime128(n)) continue;
        wa->primes_solved++;
        if (n > (u128)UINT64_MAX) wa->gt64_primes++;
        Witness128 wit;
        memset(&wit, 0, sizeof(wit));
        int wtype = 0;
        if (!solve_es_prime128(n, &wit, &wtype)) {
            wa->unresolved++;
            char bp[64];
            fprintf(stderr, "UNRESOLVED p=%s\n", u128_to_str(n, bp));
        } else {
            SurvRec rec = {n, wit.e, wtype, wit};
            insert_top(wa->top, &wa->n_top, &rec);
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
    return NULL;
}

#if defined(STAGE24_CPU_EMULATE)
struct EmuShared {
    const uint64_t *R10;
    size_t n_res;
    uint64_t G;
    U128 n_max;
    uint64_t q_casc;
    const FlatFilters *ff;
    size_t next_ri;
};

struct EmuWorkerArg {
    EmuShared *sh;
    uint64_t raw_cands, squares_skipped, after_casc;
    U128 *survs;
    size_t n_survs, cap_survs;
};

static void *emu_sieve_worker(void *arg) {
    EmuWorkerArg *wa = (EmuWorkerArg *)arg;
    EmuShared *sh = wa->sh;
    const FlatFilters *ff = sh->ff;
    uint64_t G = sh->G;
    U128 n_max = sh->n_max;
    U128 q_casc_u = u128_make(sh->q_casc, 0ULL);

    uint32_t woff[MAX_SIEVE_FILTERS];
    uint32_t boff[MAX_SIEVE_FILTERS];
    uint16_t r0_casc[MAX_CASC_SHARED];
    uint32_t chunk_words[GPU_CHUNK_WORDS];
    int n_r0_shared = (ff->n_casc < MAX_CASC_SHARED) ? ff->n_casc : MAX_CASC_SHARED;

    for (;;) {
        size_t ri = __atomic_fetch_add(&sh->next_ri, 1, __ATOMIC_RELAXED);
        if (ri >= sh->n_res) break;
        uint64_t r0 = sh->R10[ri];
        if (u128_gt(u128_make(r0, 0ULL), n_max)) continue;
        u128 diff = from_U128(n_max) - (u128)r0;
        uint64_t total_k = (uint64_t)(diff / (u128)G) + 1ULL;

        for (int fi = 0; fi < ff->n_sieve; fi++) {
            const GpuSieveFilter sf = ff->sieve_pf[fi];
            uint64_t r_mod = fast_mod64_dev(r0, (uint64_t)sf.q, sf.mu);
            uint32_t shift = (uint32_t)fast_mod64_dev(r_mod * (uint64_t)sf.invG, (uint64_t)sf.q, sf.mu);
            woff[fi] = shift >> 5;
            boff[fi] = shift & 31u;
        }
        for (int ci = 0; ci < n_r0_shared; ci++) {
            const GpuCascFilter cf = ff->casc_pf[ci];
            r0_casc[ci] = (uint16_t)fast_mod64_dev(r0, (uint64_t)cf.q, cf.mu);
        }

        for (uint64_t k0 = 0; k0 < total_k; k0 += GPU_CHUNK_K) {
            uint64_t word_base = k0 >> 5;
            uint64_t k_len = (k0 + GPU_CHUNK_K <= total_k) ? GPU_CHUNK_K : (total_k - k0);
            uint64_t n_words = (k_len + 31ULL) >> 5;
            memset(chunk_words, 0, (size_t)n_words * sizeof(uint32_t));

            for (int fi = 0; fi < ff->n_sieve; fi++) {
                const GpuSieveFilter sf = ff->sieve_pf[fi];
                const uint32_t *pat = ff->base_pat32 + sf.pat_off;
                uint32_t bo = boff[fi];
                uint32_t base_pos = fast_mod32_dev((uint32_t)((word_base + (uint64_t)woff[fi]) % (uint64_t)sf.q), sf.q, sf.mu32);
                for (uint64_t w0_i = 0; w0_i < n_words; w0_i += WORDS_PER_THREAD) {
                    uint32_t pos = fast_mod32_dev(base_pos + (uint32_t)w0_i, sf.q, sf.mu32);
                    const uint32_t *pp = pat + pos;
                    uint32_t pw0 = pp[0];
                    uint64_t lim = (w0_i + WORDS_PER_THREAD <= n_words) ? WORDS_PER_THREAD : (n_words - w0_i);
                    for (uint64_t j = 0; j < lim; j++) {
                        uint32_t pw1 = pp[j + 1];
                        chunk_words[w0_i + j] |= funnelshift_r_u32(pw0, pw1, bo);
                        pw0 = pw1;
                    }
                }
            }
            if (k_len < n_words * 32ULL) {
                uint32_t rem_bits = (uint32_t)(k_len & 31ULL);
                if (rem_bits != 0u) chunk_words[n_words - 1] |= ~((1u << rem_bits) - 1u);
            }
            for (uint64_t wi = 0; wi < n_words; wi++) {
                uint32_t alive = ~chunk_words[wi];
                uint64_t k_word = k0 + (wi << 5);
                while (alive) {
                    uint32_t b = ctz32_dev(alive);
                    alive &= (alive - 1u);
                    uint64_t k = k_word + (uint64_t)b;
                    U128 n = u128_from_r0_k_G(r0, k, G);
                    if (u128_le(n, q_casc_u) || u128_gt(n, n_max)) continue;
                    wa->raw_cands++;
                    if (check_candidate_cascade_dev(n, k, ff->first_n, ff->n_casc,
                                                    ff->casc_pf, ff->casc_S, r0_casc, n_r0_shared, &wa->squares_skipped)) {
                        wa->after_casc++;
                        if (wa->n_survs == wa->cap_survs) {
                            size_t ncap = (wa->cap_survs == 0) ? 1024 : wa->cap_survs * 2;
                            U128 *nb = (U128 *)realloc(wa->survs, ncap * sizeof(U128));
                            if (!nb) { fprintf(stderr, "OOM emu survs\n"); exit(98); }
                            wa->survs = nb;
                            wa->cap_survs = ncap;
                        }
                        wa->survs[wa->n_survs++] = n;
                    }
                }
            }
        }
    }
    return NULL;
}
#endif

int main(int argc, char **argv) {
    init_primes();
    if (!verify_published_filters()) { fprintf(stderr, "Salez parity fail\n"); return 1; }
    if (!verify_u128_device_helpers()) { fprintf(stderr, "U128 device helper self-test fail\n"); return 1; }
    printf("  Stage 24 V4 startup checks PASSED: Salez S_5..S_37 10/10 | fast_mod64/32 | "
           "mod128_barrett | mulmod128<2^84 10000/10000 | divs128(53760) | 10^21 prime OK\n");
    fflush(stdout);

    if (argc >= 2 && strcmp(argv[1], "--self-test") == 0) {
#if !defined(STAGE24_CPU_EMULATE)
        cudaDeviceProp prop;
        CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
        printf("  CUDA device: %s | SM %d.%d | SMs=%d | VRAM=%.2f GiB | ECC=%s\n",
               prop.name, prop.major, prop.minor, prop.multiProcessorCount,
               (double)prop.totalGlobalMem / (1024.0 * 1024.0 * 1024.0),
               prop.ECCEnabled ? "ENABLED" : "disabled");
#else
        printf("  Backend: cpu_emulate (identical U128 device helpers & 32-bit funnel-shift logic)\n");
#endif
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

        if (q_casc > MAX_FILTER_Q || q_pool > q_casc || n_sieve < 0 || n_sieve > MAX_SIEVE_FILTERS) {
            fprintf(stderr, "Invalid parameters: n_sieve=%d (max %d), q_pool=%u, q_casc=%u (max %u)\n",
                    n_sieve, (int)MAX_SIEVE_FILTERS, q_pool, q_casc, (unsigned)MAX_FILTER_Q);
            return 2;
        }

        char bnmax[64];
        u128_to_str(n_max, bnmax);
        const char *backend_name =
#if !defined(STAGE24_CPU_EMULATE)
            "cuda_sm89";
#else
            "cpu_emulate";
#endif
        char dev_name[256] = "CPU_EMULATE";
        int ecc_enabled = 0;
        double vram_gib = 0.0;
#if !defined(STAGE24_CPU_EMULATE)
        cudaDeviceProp prop;
        CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
        snprintf(dev_name, sizeof(dev_name), "%s", prop.name);
        ecc_enabled = prop.ECCEnabled ? 1 : 0;
        vram_gib = (double)prop.totalGlobalMem / (1024.0 * 1024.0 * 1024.0);
#endif
        printf("==========================================================================\n");
        printf("STAGE 24 (%s): G_10(*,%u) <= %s | Device=%s (ECC=%s)\n",
               backend_name, m10, bnmax, dev_name, ecc_enabled ? "ON" : "OFF");
        printf("  Base slice [%d, %d) | max_kill_d=%llu | n_sieve=%d first_n=%d q_pool=%u q_casc=%u\n",
               b0, b1, (unsigned long long)max_kill_d, n_sieve, first_n, q_pool, q_casc);
        printf("==========================================================================\n");
        fflush(stdout);

        LiftedSlice ls = load_and_lift_g10_slice(wpath, b0, b1, m10, max_kill_d);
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

        FlatFilters ff = build_flat_filters(G, n_sieve, first_n, q_pool, q_casc);
        printf("  Filters ready: StageA=%d (est_surv=%.4e, pat32=%zu words) | StageB=%d (first_n=%d pre-sq)\n",
               ff.n_sieve, ff.est_surv_A, ff.total_pat32, ff.n_casc, ff.first_n);
        if (!verify_pat32_funnelshift_parity(G, ls.R10, ls.nR10_final, &ff)) return 2;

        int nth = get_num_threads();
        double t_sieve0 = now_sec();
        double overlapped_solve_s = 0.0;
        double solve_wall_s = 0.0;
        uint64_t tot_raw = 0, tot_sq = 0, tot_aft = 0;
        SolveWorkerArg swa[MAX_HOST_THREADS];
        memset(swa, 0, sizeof(swa));

#if !defined(STAGE24_CPU_EMULATE)
        /* Upload constant filter tables once */
        GpuSieveFilter *d_sieve_pf = NULL;
        uint32_t *d_base_pat32 = NULL;
        GpuCascFilter *d_casc_pf = NULL;
        uint8_t *d_casc_S = NULL;
        CUDA_CHECK(cudaMalloc(&d_sieve_pf, (size_t)(ff.n_sieve > 0 ? ff.n_sieve : 1) * sizeof(GpuSieveFilter)));
        CUDA_CHECK(cudaMalloc(&d_base_pat32, (ff.total_pat32 > 0 ? ff.total_pat32 : 1) * sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_casc_pf, (size_t)(ff.n_casc > 0 ? ff.n_casc : 1) * sizeof(GpuCascFilter)));
        CUDA_CHECK(cudaMalloc(&d_casc_S, (ff.total_casc_S > 0 ? ff.total_casc_S : 1)));
        if (ff.n_sieve > 0) {
            CUDA_CHECK(cudaMemcpy(d_sieve_pf, ff.sieve_pf, (size_t)ff.n_sieve * sizeof(GpuSieveFilter), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(d_base_pat32, ff.base_pat32, ff.total_pat32 * sizeof(uint32_t), cudaMemcpyHostToDevice));
        }
        if (ff.n_casc > 0) {
            CUDA_CHECK(cudaMemcpy(d_casc_pf, ff.casc_pf, (size_t)ff.n_casc * sizeof(GpuCascFilter), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(d_casc_S, ff.casc_S, ff.total_casc_S, cudaMemcpyHostToDevice));
        }

        uint64_t batch_cap = DEFAULT_RES_BATCH;
        if (ls.nR10_final < batch_cap) batch_cap = (uint64_t)(ls.nR10_final > 0 ? ls.nR10_final : 1);
        uint64_t *d_R10 = NULL;
        U128 *d_survs = NULL;
        unsigned long long *d_surv_idx = NULL, *d_raw = NULL, *d_sq = NULL, *d_aft = NULL;
        unsigned int *d_overflow = NULL;
        CUDA_CHECK(cudaMalloc(&d_R10, (size_t)batch_cap * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&d_survs, (size_t)DEFAULT_MAX_SURVIVORS * sizeof(U128)));
        CUDA_CHECK(cudaMalloc(&d_surv_idx, sizeof(unsigned long long)));
        CUDA_CHECK(cudaMalloc(&d_raw, sizeof(unsigned long long)));
        CUDA_CHECK(cudaMalloc(&d_sq, sizeof(unsigned long long)));
        CUDA_CHECK(cudaMalloc(&d_aft, sizeof(unsigned long long)));
        CUDA_CHECK(cudaMalloc(&d_overflow, sizeof(unsigned int)));

        /* V4-Opt 4: Overlap CPU HostSolve of batch b-1 while GPU executes batch b */
        U128 *h_prev_survs = (U128 *)malloc((size_t)DEFAULT_MAX_SURVIVORS * sizeof(U128));
        if (!h_prev_survs) { fprintf(stderr, "OOM h_prev_survs\n"); exit(92); }
        size_t n_prev_survs = 0;

        U128 n_max_u = to_U128(n_max);
        for (size_t off = 0; off < ls.nR10_final; off += (size_t)batch_cap) {
            size_t cnt = ls.nR10_final - off;
            if (cnt > (size_t)batch_cap) cnt = (size_t)batch_cap;
            CUDA_CHECK(cudaMemcpy(d_R10, ls.R10 + off, cnt * sizeof(uint64_t), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemset(d_surv_idx, 0, sizeof(unsigned long long)));
            CUDA_CHECK(cudaMemset(d_raw, 0, sizeof(unsigned long long)));
            CUDA_CHECK(cudaMemset(d_sq, 0, sizeof(unsigned long long)));
            CUDA_CHECK(cudaMemset(d_aft, 0, sizeof(unsigned long long)));
            CUDA_CHECK(cudaMemset(d_overflow, 0, sizeof(unsigned int)));

            S24_LAUNCH_KERNEL((unsigned int)cnt, BLOCK_THREADS,
                d_R10, (uint64_t)cnt, G, n_max_u, (uint64_t)q_casc,
                d_sieve_pf, ff.n_sieve, d_base_pat32,
                d_casc_pf, ff.n_casc, ff.first_n, d_casc_S,
                d_survs, d_surv_idx, (unsigned long long)DEFAULT_MAX_SURVIVORS, d_overflow,
                d_raw, d_sq, d_aft);
            CUDA_CHECK(cudaGetLastError());

            if (n_prev_survs > 0) {
                double t_ov0 = now_sec();
                SolveShared ssh = {h_prev_survs, n_prev_survs, 0};
                pthread_t sths[MAX_HOST_THREADS];
                for (int t = 0; t < nth; t++) {
                    swa[t].sh = &ssh;
                    pthread_create(&sths[t], NULL, solve_worker, &swa[t]);
                }
                for (int t = 0; t < nth; t++) pthread_join(sths[t], NULL);
                overlapped_solve_s += now_sec() - t_ov0;
                n_prev_survs = 0;
            }

            CUDA_CHECK(cudaDeviceSynchronize());

            unsigned long long h_idx = 0, h_raw = 0, h_sq = 0, h_aft = 0;
            unsigned int h_ov = 0;
            CUDA_CHECK(cudaMemcpy(&h_idx, d_surv_idx, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(&h_raw, d_raw, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(&h_sq, d_sq, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(&h_aft, d_aft, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(&h_ov, d_overflow, sizeof(unsigned int), cudaMemcpyDeviceToHost));
            if (h_ov || h_idx > (unsigned long long)DEFAULT_MAX_SURVIVORS) {
                fprintf(stderr, "FATAL: survivor buffer overflow (h_idx=%llu > %llu)\n",
                        h_idx, (unsigned long long)DEFAULT_MAX_SURVIVORS);
                exit(91);
            }
            tot_raw += (uint64_t)h_raw;
            tot_sq  += (uint64_t)h_sq;
            tot_aft += (uint64_t)h_aft;
            if (h_idx > 0) {
                CUDA_CHECK(cudaMemcpy(h_prev_survs, d_survs, (size_t)h_idx * sizeof(U128), cudaMemcpyDeviceToHost));
                n_prev_survs = (size_t)h_idx;
            }
        }
        double sieve_wall_s = now_sec() - t_sieve0;

        /* Non-overlapped tail HostSolve for the final GPU batch */
        if (n_prev_survs > 0) {
            double t_solve0 = now_sec();
            SolveShared ssh = {h_prev_survs, n_prev_survs, 0};
            pthread_t sths[MAX_HOST_THREADS];
            for (int t = 0; t < nth; t++) {
                swa[t].sh = &ssh;
                pthread_create(&sths[t], NULL, solve_worker, &swa[t]);
            }
            for (int t = 0; t < nth; t++) pthread_join(sths[t], NULL);
            solve_wall_s = now_sec() - t_solve0;
        }
        free(h_prev_survs);

        CUDA_CHECK(cudaFree(d_sieve_pf));
        CUDA_CHECK(cudaFree(d_base_pat32));
        CUDA_CHECK(cudaFree(d_casc_pf));
        CUDA_CHECK(cudaFree(d_casc_S));
        CUDA_CHECK(cudaFree(d_R10));
        CUDA_CHECK(cudaFree(d_survs));
        CUDA_CHECK(cudaFree(d_surv_idx));
        CUDA_CHECK(cudaFree(d_raw));
        CUDA_CHECK(cudaFree(d_sq));
        CUDA_CHECK(cudaFree(d_aft));
        CUDA_CHECK(cudaFree(d_overflow));
#else
        U128 *all_survs = NULL;
        size_t n_all_survs = 0, cap_all_survs = 0;
        EmuShared esh = {ls.R10, ls.nR10_final, G, to_U128(n_max), (uint64_t)q_casc, &ff, 0};
        pthread_t eths[MAX_HOST_THREADS];
        EmuWorkerArg ewa[MAX_HOST_THREADS];
        memset(ewa, 0, sizeof(ewa));
        for (int t = 0; t < nth; t++) {
            ewa[t].sh = &esh;
            pthread_create(&eths[t], NULL, emu_sieve_worker, &ewa[t]);
        }
        for (int t = 0; t < nth; t++) {
            pthread_join(eths[t], NULL);
            tot_raw += ewa[t].raw_cands;
            tot_sq  += ewa[t].squares_skipped;
            tot_aft += ewa[t].after_casc;
            if (ewa[t].n_survs > 0) {
                size_t need = n_all_survs + ewa[t].n_survs;
                if (need > cap_all_survs) {
                    size_t ncap = (cap_all_survs == 0) ? need : cap_all_survs;
                    while (ncap < need) ncap *= 2;
                    U128 *nb = (U128 *)realloc(all_survs, ncap * sizeof(U128));
                    if (!nb) { fprintf(stderr, "OOM all_survs\n"); exit(92); }
                    all_survs = nb;
                    cap_all_survs = ncap;
                }
                memcpy(all_survs + n_all_survs, ewa[t].survs, ewa[t].n_survs * sizeof(U128));
                n_all_survs += ewa[t].n_survs;
            }
            free(ewa[t].survs);
        }
        double sieve_wall_s = now_sec() - t_sieve0;

        /* Host multi-threaded 13-base Miller-Rabin + ES witness solve */
        double t_solve0 = now_sec();
        SolveShared ssh = {all_survs, n_all_survs, 0};
        pthread_t sths[MAX_HOST_THREADS];
        for (int t = 0; t < nth; t++) {
            swa[t].sh = &ssh;
            pthread_create(&sths[t], NULL, solve_worker, &swa[t]);
        }
        for (int t = 0; t < nth; t++) pthread_join(sths[t], NULL);
        solve_wall_s = now_sec() - t_solve0;
        free(all_survs);
#endif
        double total_wall_s = ls.lift_s + sieve_wall_s + solve_wall_s;

        uint64_t tot_p = 0, tot_gt64 = 0, tot_unres = 0;
        size_t total_wits = 0;
        SurvRec gtop[TOP_K]; int n_gtop = 0;
        for (int t = 0; t < nth; t++) {
            tot_p += swa[t].primes_solved;
            tot_gt64 += swa[t].gt64_primes;
            tot_unres += swa[t].unresolved;
            total_wits += swa[t].n_all_wits;
            for (int i = 0; i < swa[t].n_top; i++) insert_top(gtop, &n_gtop, &swa[t].top[i]);
        }

        /* Canonical ascending-p sorted TSV output */
        SurvRec *merged_wits = (SurvRec *)malloc((total_wits > 0 ? total_wits : 1) * sizeof(SurvRec));
        if (!merged_wits) { fprintf(stderr, "OOM merged_wits\n"); exit(98); }
        size_t mpos = 0;
        for (int t = 0; t < nth; t++) {
            if (swa[t].n_all_wits > 0) {
                memcpy(merged_wits + mpos, swa[t].all_wits, swa[t].n_all_wits * sizeof(SurvRec));
                mpos += swa[t].n_all_wits;
            }
            free(swa[t].all_wits);
        }
        if (total_wits > 1) qsort(merged_wits, total_wits, sizeof(SurvRec), cmp_surv_p_asc);

        FILE *tf = fopen(tsv_out, "w");
        if (!tf) { fprintf(stderr, "Cannot write %s\n", tsv_out); free(merged_wits); return 3; }
        fprintf(tf, "p\te\ttype\ta\tb\tc\td\n");
        size_t written = total_wits;
        u128 min_p = (total_wits > 0) ? merged_wits[0].p : 0;
        u128 max_p = (total_wits > 0) ? merged_wits[total_wits - 1].p : 0;
        char bp[64], ba[64], bb[64], bc[64], bd[64];
        for (size_t i = 0; i < total_wits; i++) {
            const SurvRec *r = &merged_wits[i];
            fprintf(tf, "%s\t%d\t%s\t%s\t%s\t%s\t%s\n",
                    u128_to_str(r->p, bp), r->min_e, (r->type == 1) ? "I" : "II",
                    u128_to_str(r->w.a, ba), u128_to_str(r->w.b, bb),
                    u128_to_str(r->w.c, bc), u128_to_str(r->w.d, bd));
        }
        fclose(tf);
        free(merged_wits);

        double eff_sieve = ((double)n_max * frac) / (sieve_wall_s + solve_wall_s);
        double eff_total = ((double)n_max * frac) / total_wall_s;
        printf("  Lift=%.3fs | KernelSieve=%.3fs | HostSolve=%.3fs | Total=%.3fs (slice %.4f%%)\n",
               ls.lift_s, sieve_wall_s, solve_wall_s, total_wall_s, 100.0 * frac);
        printf("  Throughput: sieve+solve=%.3e ints/s | lift+sieve+solve=%.3e ints/s\n", eff_sieve, eff_total);
        printf("  Counts: raw=%llu sq=%llu casc=%llu primes=%llu (gt2^64=%llu) unres=%llu\n",
               (unsigned long long)tot_raw, (unsigned long long)tot_sq,
               (unsigned long long)tot_aft, (unsigned long long)tot_p,
               (unsigned long long)tot_gt64, (unsigned long long)tot_unres);
        printf("  Dumped %zu witnesses -> %s (max_p=%s)\n", written, tsv_out, u128_to_str(max_p, bp));

        FILE *jf = fopen(json_out, "w");
        if (!jf) { fprintf(stderr, "Cannot write %s\n", json_out); return 3; }
        const char *wbase = strrchr(wpath, '/');
        const char *wbase2 = strrchr(wpath, '\\');
        if (wbase2 && (!wbase || wbase2 > wbase)) wbase = wbase2;
        wbase = wbase ? (wbase + 1) : wpath;
        fprintf(jf, "{\n");
        fprintf(jf, "  \"backend\": \"%s\", \"device\": \"%s\", \"ecc_enabled\": %s, \"vram_gib\": %.2f,\n",
                backend_name, dev_name, ecc_enabled ? "true" : "false", vram_gib);
        fprintf(jf, "  \"n_max\": \"%s\",\n", bnmax);
        fprintf(jf, "  \"wheel_base\": \"%s\",\n", wbase);
        fprintf(jf, "  \"G_9\": %llu, \"G_10\": %llu, \"m9\": %u, \"m10\": %u,\n",
                (unsigned long long)ls.G9, (unsigned long long)ls.G10, ls.m9, ls.m10);
        fprintf(jf, "  \"base_slice\": [%d, %d], \"nR9_total\": %d, \"slice_frac\": %.8f,\n",
                ls.b_start, ls.b_end, ls.nR9_total, frac);
        fprintf(jf, "  \"max_kill_d\": %llu, \"slice_R10_final\": %zu,\n",
                (unsigned long long)max_kill_d, ls.nR10_final);
        fprintf(jf, "  \"n_sieve\": %d, \"first_n\": %d, \"q_pool\": %u, \"q_cascade\": %u,\n",
                ff.n_sieve, ff.first_n, q_pool, q_casc);
        fprintf(jf, "  \"engine_version\": \"v4\", \"overlapped_solve_s\": %.4f,\n", overlapped_solve_s);
        fprintf(jf, "  \"lift_wall_s\": %.4f, \"sieve_wall_s\": %.4f, \"solve_wall_s\": %.4f, \"total_wall_s\": %.4f,\n",
                ls.lift_s, sieve_wall_s, solve_wall_s, total_wall_s);
        fprintf(jf, "  \"sieve_ints_per_s\": %.6e, \"total_ints_per_s\": %.6e,\n", eff_sieve, eff_total);
        fprintf(jf, "  \"raw_cands\": %llu, \"squares_skipped\": %llu, \"after_cascade\": %llu,\n",
                (unsigned long long)tot_raw, (unsigned long long)tot_sq, (unsigned long long)tot_aft);
        fprintf(jf, "  \"primes_solved\": %llu, \"primes_gt_u64\": %llu, \"unresolved\": %llu,\n",
                (unsigned long long)tot_p, (unsigned long long)tot_gt64, (unsigned long long)tot_unres);
        fprintf(jf, "  \"min_p\": \"%s\", \"max_p\": \"%s\",\n",
                u128_to_str(min_p, ba), u128_to_str(max_p, bb));
        fprintf(jf, "  \"witnesses_dumped\": %zu,\n", written);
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
        free_flat_filters(&ff);
        free(ls.R10);
        return (tot_unres == 0) ? 0 : 1;
    }

    fprintf(stderr, "Usage:\n  %s --self-test\n"
                    "  %s --run <N_max> <wheel_G9> <m10> <max_kill_d> <n_sieve> <first_n> "
                    "<q_pool> <q_casc> <b0> <b1> <json> <tsv>\n",
            argv[0], argv[0]);
    return 1;
}
