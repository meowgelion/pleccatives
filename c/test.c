/*
 * test.c -- checks plec.h against a deliberately dumb reference.
 *
 *   cc -O2 -o test test.c && ./test          (add full16=1 to the env for the
 *                                             4.3 billion pair 16-bit sweep)
 *
 * 8 bits: every pair (and every triple for the associativity theorem).
 * 16 bits: every pair for addition if full16 is set, otherwise 50 million random.
 * 32/64/128 bits: every pair of "edge" codes around the block boundaries,
 * plus millions of random pairs.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "plec.h"

static long checks = 0, failures = 0;
#define check(cond, ...) do { checks++; if (!(cond)) { failures++; \
    if (failures < 20) { printf("FAIL %s:%d  ", __FILE__, __LINE__); printf(__VA_ARGS__); printf("\n"); } } } while (0)

/* ---- random numbers ---- */
static uint64_t rs[2] = {0x9e3779b97f4a7c15ull, 0xd1b54a32d192ed03ull};
static uint64_t rnd64(void) {
    uint64_t s1 = rs[0]; const uint64_t s0 = rs[1];
    rs[0] = s0; s1 ^= s1 << 23; rs[1] = s1 ^ s0 ^ (s1 >> 17) ^ (s0 >> 26);
    return rs[1] + s0;
}
static plec_u128 rnd128(void) { return ((plec_u128)rnd64() << 64) | rnd64(); }

/* ---- the dumb reference: work with (ray, size) pairs and plain arithmetic ---- */
typedef struct { int ray; plec_u128 size; } num;   /* ray ignored when size == 0 */

static int num_eq(num a, num b) {
    if (a.size == 0 || b.size == 0) return a.size == b.size;
    return a.ray == b.ray && a.size == b.size;
}

/* the Arms rules exactly as stated */
static num ref_add(num a, num b) {
    if (a.size == 0) return b;
    if (b.size == 0) return a;
    if (a.ray == b.ray) return (num){a.ray, a.size + b.size};
    if (a.size > b.size) return (num){a.ray, a.size - b.size};
    if (b.size > a.size) return (num){b.ray, b.size - a.size};
    return (num){0, 0};
}

#define ref_define(bits, ty)                                                             \
static num dec##bits(ty c) {                                                             \
    const plec_u128 cap = plec##bits##_max();                                             \
    plec_u128 v = c;                                                                 \
    if (v == 0) return (num){0, 0};                                                  \
    if (v <= cap) return (num){plec_ray_pos, v};                                           \
    if (v <= 2 * cap) return (num){plec_ray_plec, v - cap};                                  \
    return (num){plec_ray_neg, v - 2 * cap};                                               \
}                                                                                    \
static int fits##bits(num a) { return a.size <= (plec_u128)plec##bits##_max(); }           \
static ty enc##bits(num a) {                                                             \
    if (a.size == 0) return 0;                                                       \
    return (ty)((plec_u128)a.ray * plec##bits##_max() + a.size);                         \
}                                                                                    \
static num sat##bits(num a) {                                                           \
    if (!fits##bits(a)) a.size = plec##bits##_max();                                       \
    return a;                                                                        \
}                                                                                    \
static void check_pair##bits(ty x, ty y) {                                                \
    num a = dec##bits(x), b = dec##bits(y);                                                \
    /* roundtrip */                                                                  \
    check(enc##bits(a) == x, "W=%d roundtrip", bits);                                      \
    /* addition */                                                                   \
    plec_status st = plec_ok;                                                        \
    ty s = plec##bits##_add(x, y, &st);                                                  \
    num want = ref_add(a, b);                                                        \
    check(num_eq(dec##bits(s), sat##bits(want)), "W=%d add", bits);                           \
    check((st == plec_overflow) == !fits##bits(want), "W=%d add overflow flag", bits);     \
    check(plec##bits##_add(y, x, NULL) == s, "W=%d add commutes", bits);                   \
    /* rotation and the +/- swap are symmetries of addition (when it fits) */        \
    if (fits##bits(want)) {                                                             \
        check(plec##bits##_rot(s) == plec##bits##_add(plec##bits##_rot(x), plec##bits##_rot(y), NULL), \
              "W=%d rot is an automorphism", bits);                                     \
        check(plec##bits##_swap(s) == plec##bits##_add(plec##bits##_swap(x), plec##bits##_swap(y), NULL), \
              "W=%d swap is an automorphism", bits);                                    \
    }                                                                                \
    /* multiplication */                                                             \
    st = plec_ok;                                                                    \
    ty p = plec##bits##_mul(x, y, &st);                                                  \
    plec_u128 prod; int ov = __builtin_mul_overflow(a.size, b.size, &prod);          \
    num wantp = (a.size == 0 || b.size == 0) ? (num){0, 0}                           \
              : (num){(a.ray + b.ray) % 3, prod};                                    \
    if (ov) { check(st == plec_overflow, "W=%d mul overflow flag (wide)", bits); }      \
    else {                                                                           \
        check(num_eq(dec##bits(p), sat##bits(wantp)), "W=%d mul", bits);                      \
        check((st == plec_overflow) == !fits##bits(wantp), "W=%d mul overflow flag", bits); \
    }                                                                                \
    /* rot is multiplication by |1 */                                                \
    check(plec##bits##_rot(x) == plec##bits##_mul(plec##bits##_make(plec_ray_plec, 1, NULL), x, NULL), \
          "W=%d rot = times |1", bits);                                                 \
    /* division with remainder */                                                    \
    st = plec_ok;                                                                    \
    ty q, r;                                                                          \
    plec##bits##_divmod(x, y, &q, &r, &st);                                             \
    if (y == 0) { check(st == plec_div_zero && q == 0 && r == 0, "W=%d div0", bits); }  \
    else {                                                                           \
        check(st == plec_ok, "W=%d div status", bits);                                  \
        num nq = dec##bits(q), nr = dec##bits(r);                                          \
        check(nr.size < b.size, "W=%d remainder small", bits);                          \
        check(nr.size == 0 || nr.ray == a.ray, "W=%d remainder on x's ray", bits);      \
        plec_u128 qb; __builtin_mul_overflow(nq.size, b.size, &qb);                  \
        num back = ref_add((num){(nq.ray + b.ray) % 3, qb}, nr);                     \
        check(num_eq(back, a), "W=%d q*y + r == x", bits);                              \
    }                                                                                \
    /* subtraction: every answer adds back, and the count follows the rule */        \
    st = plec_ok;                                                                    \
    plec##bits##_set d = plec##bits##_sub(x, y, &st);                                      \
    if (st == plec_ok) {                                                             \
        check(plec##bits##_add(y, d.a, NULL) == x, "W=%d sub adds back (a)", bits);        \
        if (d.n == 2) {                                                              \
            check(plec##bits##_add(y, d.b, NULL) == x, "W=%d sub adds back (b)", bits);    \
            check(d.a != d.b, "W=%d two distinct answers", bits);                       \
        }                                                                            \
        int undershoot = y != 0 && (x == 0 || (a.ray == b.ray && a.size < b.size));  \
        check(d.n == (undershoot ? 2 : 1), "W=%d sub count", bits);                     \
    }                                                                                \
}

ref_define(8, uint8_t)
ref_define(16, uint16_t)
ref_define(32, uint32_t)
ref_define(64, uint64_t)
ref_define(128, plec_u128)

/* 8 bits: subtraction against brute force over all 256 candidates */
static void sub_bruteforce8(void) {
    for (int x = 0; x < 256; x++)
        for (int y = 0; y < 256; y++) {
            int sols[256], n = 0;
            for (int z = 0; z < 256; z++) {
                plec_status st = plec_ok;
                if (plec8_add((uint8_t)y, (uint8_t)z, &st) == x && st == plec_ok) sols[n++] = z;
            }
            plec_status st = plec_ok;
            plec8_set d = plec8_sub((uint8_t)x, (uint8_t)y, &st);
            if (st != plec_ok) { check(n == 0, "sub8 overflow means no exact answer"); continue; }
            check(n == d.n, "sub8 count x=%d y=%d brute=%d got=%d", x, y, n, d.n);
            int found_a = 0, found_b = d.n < 2;
            for (int i = 0; i < n; i++) { found_a |= sols[i] == d.a; if (d.n == 2) found_b |= sols[i] == d.b; }
            check(found_a && found_b, "sub8 answers match brute force");
        }
}

/* 8 bits: the associator theorem over every triple */
static void assoc_theorem8(void) {
    for (int x = 0; x < 256; x++)
        for (int y = 0; y < 256; y++)
            for (int z = 0; z < 256; z++) {
                plec_status s1 = plec_ok, s2 = plec_ok;
                uint8_t l = plec8_add(plec8_add(x, y, &s1), z, &s1);
                uint8_t r = plec8_add(x, plec8_add(y, z, &s2), &s2);
                if (s1 != plec_ok || s2 != plec_ok) continue;
                int rx = plec8_ray(x), ry = plec8_ray(y), rz = plec8_ray(z);
                int three = x && y && z && rx != ry && ry != rz && rx != rz;
                int fails = three && plec8_size(y) < plec8_size(x) + plec8_size(z);
                check((l != r) == fails, "assoc theorem x=%d y=%d z=%d", x, y, z);
            }
}

/* hyperaddition accumulator vs brute-force annihilation, small piles */
static void accumulator_tests(void) {
    for (int trial = 0; trial < 20000; trial++) {
        int n = 1 + (int)(rnd64() % 6);
        plec_acc acc; plec_acc_init(&acc);
        uint8_t xs[6];
        int tot[3] = {0, 0, 0};
        for (int i = 0; i < n; i++) {
            int ray = (int)(rnd64() % 3), size = 1 + (int)(rnd64() % 5);
            xs[i] = plec8_make(ray, (uint8_t)size, NULL);
            plec_acc_add8(&acc, xs[i]);
            tot[ray] += size;
        }
        /* brute force: every way to annihilate pairs */
        int reach[3][64] = {{0}}, reach0 = 0;
        for (int u = 0; u <= tot[0] && u <= tot[2]; u++)          /* + vs - */
            for (int v = 0; v <= tot[0] - u && v <= tot[1]; v++)  /* + vs | */
                for (int w = 0; w <= tot[2] - u && w <= tot[1] - v; w++) {
                    int rem[3] = {tot[0] - u - v, tot[1] - v - w, tot[2] - u - w};
                    int live = (rem[0] > 0) + (rem[1] > 0) + (rem[2] > 0);
                    if (live == 0) reach0 = 1;
                    if (live == 1) for (int k = 0; k < 3; k++) if (rem[k]) reach[k][rem[k]] = 1;
                }
        check(plec_acc_contains(&acc, 0, 0) == reach0, "acc zero");
        for (int k = 0; k < 3; k++)
            for (int s = 1; s < 64; s++)
                check(plec_acc_contains(&acc, k, (plec_u128)s) == reach[k][s], "acc contains");
        /* any left-to-right fold lands inside */
        uint8_t f = 0;
        for (int i = 0; i < n; i++) f = plec8_add(f, xs[i], NULL);
        check(plec_acc_contains(&acc, plec8_ray(f), plec8_size(f)), "fold inside hypersum");
        /* ball: radius = smallest total, centered at Balance */
        int ray; plec_u128 b; plec_acc_balance(&acc, &ray, &b);
        int mn = tot[0] < tot[1] ? tot[0] : tot[1]; mn = mn < tot[2] ? mn : tot[2];
        check(plec_acc_radius(&acc) == (plec_u128)mn, "acc radius");
        check(plec_acc_contains(&acc, ray, b) == (mn % 2 == 0), "Balance reachable iff radius even");
    }
}

#define edge_test(bits, ty)                                                              \
static void edges##bits(long randoms) {                                                 \
    const ty cap = plec##bits##_max();                                                     \
    ty e[] = {0, 1, 2, 3, cap / 2, cap - 2, cap - 1, cap, cap + 1, cap + 2, cap + cap / 2,            \
             2 * cap - 1, 2 * cap, 2 * cap + 1, 2 * cap + 2, 2 * cap + cap / 2, (ty)(3 * cap - 1), (ty)(3 * cap)}; \
    int ne = (int)(sizeof e / sizeof e[0]);                                          \
    for (int i = 0; i < ne; i++) for (int j = 0; j < ne; j++) check_pair##bits(e[i], e[j]); \
    for (long k = 0; k < randoms; k++) {                                             \
        ty x = (ty)rnd128(), y = (ty)rnd128();                                          \
        /* half the time make them small so products and sums don't just overflow */ \
        if (k & 1) { x = plec##bits##_make((int)(rnd64() % 3), (ty)(rnd64() % 1000), NULL); \
                     y = plec##bits##_make((int)(rnd64() % 3), (ty)(1 + rnd64() % 1000), NULL); } \
        check_pair##bits(x, y);                                                         \
    }                                                                                \
}
edge_test(16, uint16_t)
edge_test(32, uint32_t)
edge_test(64, uint64_t)
edge_test(128, plec_u128)

int main(void) {
    printf("8-bit: all 65536 pairs ...\n");
    for (int x = 0; x < 256; x++) for (int y = 0; y < 256; y++) check_pair8((uint8_t)x, (uint8_t)y);
    printf("8-bit: subtraction vs brute force ...\n");
    sub_bruteforce8();
    printf("8-bit: associator theorem on all 16.7M triples ...\n");
    assoc_theorem8();
    printf("hyperaddition accumulator ...\n");
    accumulator_tests();
    if (getenv("full16")) {
        printf("16-bit: all 4.3 billion pairs for addition ...\n");
        for (uint32_t x = 0; x < 65536; x++) for (uint32_t y = 0; y < 65536; y++) {
            plec_status st = plec_ok;
            uint16_t s = plec16_add((uint16_t)x, (uint16_t)y, &st);
            num want = ref_add(dec16((uint16_t)x), dec16((uint16_t)y));
            check(num_eq(dec16(s), sat16(want)) && ((st != 0) == !fits16(want)), "add16 x=%u y=%u", x, y);
        }
    }
    printf("16/32/64/128-bit: edges + random ...\n");
    edges16(50000000); edges32(5000000); edges64(5000000); edges128(5000000);
    printf("\n%ld checks, %ld failures\n", checks, failures);
    return failures != 0;
}
