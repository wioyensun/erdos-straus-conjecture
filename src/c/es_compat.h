#ifndef ES_COMPAT_H
#define ES_COMPAT_H

/* Must be defined before any standard C header on POSIX platforms. */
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

#if defined(_WIN32)
#  include <malloc.h>
#endif

/* Cross-platform aligned allocation matching Windows _aligned_malloc(size, alignment). */
static inline void *es_aligned_malloc(size_t size, size_t alignment) {
#if defined(_WIN32)
    return _aligned_malloc(size, alignment);
#else
    if (alignment < sizeof(void *)) alignment = sizeof(void *);
    void *ptr = NULL;
    if (posix_memalign(&ptr, alignment, size) != 0) return NULL;
    return ptr;
#endif
}

/* Cross-platform free matching es_aligned_malloc. */
static inline void es_aligned_free(void *ptr) {
#if defined(_WIN32)
    _aligned_free(ptr);
#else
    free(ptr);
#endif
}

/* Cross-platform 64-bit file seek matching _fseeki64(fp, offset, whence). */
static inline int es_fseek64(FILE *fp, int64_t offset, int whence) {
#if defined(_WIN32)
    return _fseeki64(fp, (long long)offset, whence);
#else
    return fseeko(fp, (off_t)offset, whence);
#endif
}

#endif /* ES_COMPAT_H */
