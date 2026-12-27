#include <stdio.h>
#include <stdint.h>

int main(void) {
    /* Verify 4/73 = 1/20 + 1/219 + 1/4380 using exact 64-bit integer math */
    uint64_t p = 73, x = 20, y = 219, z = 4380;
    uint64_t lhs = 4 * x * y * z;
    uint64_t rhs = p * (x * y + x * z + y * z);
    printf("GCC -O3 OK: 4/%llu = 1/%llu + 1/%llu + 1/%llu (lhs=%llu, rhs=%llu, match=%d)\n",
           (unsigned long long)p,
           (unsigned long long)x,
           (unsigned long long)y,
           (unsigned long long)z,
           (unsigned long long)lhs,
           (unsigned long long)rhs,
           lhs == rhs);
    return (lhs == rhs) ? 0 : 1;
}
