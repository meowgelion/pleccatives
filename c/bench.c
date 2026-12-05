/*
 * bench.c -- how much does each way of storing pleccatives cost?
 *
 *   cc -O2 -o bench bench.c && ./bench
 *
 * All 32-bit. Numbers in docs/08 are from `-O3 -march=native` (and `-O2` for comparison). Each test adds two arrays of 1M numbers elementwise, many times,
 * and reports nanoseconds per addition. Three kinds of data:
 *   mixed      every sign equally likely
 *   mostly     95% ordinary (+/-), 5% pleccative
 *   ordinary   no pleccatives at all
 *
 * Encodings:
 *   int32      plain machine addition (baseline, can't do pleccatives)
 *   thirds     plec.h: 0 | +1..+M | |1..|M | -1..-M, M = 0x55555555
 *   tag        top 2 bits = sign (00 + / 01 | / 10 - / 11 error), 30-bit size
 *   idea1      two's complement for ordinary numbers; codes whose top two bits
 *              are 01 are pleccative (the "second bit is the plec flag" idea)
 *   idea3      separate flag: struct { int32 value; uint8 is_plec; } (8 bytes)
 */
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "plec.h"

#define n_elems (1 << 20)
#define reps 200

static double now(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}
static uint64_t rs = 88172645463325252ull;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

/* ---------------- tag encoding ---------------- */
#define tag_nap 3u
static inline uint32_t tag_make(uint32_t ray, uint32_t size) {
    return size == 0 ? 0 : (ray << 30) | size;
}
static inline uint32_t tag_add(uint32_t x, uint32_t y) {   /* branchless, like thirds */
    uint32_t tx = x >> 30, ty = y >> 30, sx = x & 0x3fffffff, sy = y & 0x3fffffff;
    uint32_t s = sx + sy;
    uint32_t same = s > 0x3fffffff ? 0xffffffffu : (tx << 30) | s;
    uint32_t big = sx >= sy ? x : y, small = sx >= sy ? sy : sx;
    uint32_t diff = sx == sy ? 0 : big - small;
    /* a zero with a stale tag behaves like size 0: same rule works */
    uint32_t r = (tx == ty || sx == 0 || sy == 0) ? (sx == 0 ? y : sy == 0 ? x : same) : diff;
    return (tx == tag_nap || ty == tag_nap) ? 0xffffffffu : r;
}

/* ---------------- idea 1: two's complement + pleccative window ---------------- */
/* top two bits 00 or 11: ordinary int in [-2^30, 2^30). 01: |(low30 + 1). 10: error */
static inline int i1_ordinary(uint32_t c) { return ((c >> 30) == 0) | ((c >> 30) == 3); }
static inline uint32_t i1_add(uint32_t x, uint32_t y) {
    if (i1_ordinary(x) & i1_ordinary(y)) {           /* fast path: one machine add */
        uint32_t s = x + y;
        if (i1_ordinary(s)) return s;
        return 0x80000000u;                          /* overflow -> error code */
    }
    /* slow path: unpack to (ray, size), do the Arms rule, pack again */
    int rx, ry; uint32_t sx, sy;
    if ((x >> 30) == 1) { rx = 1; sx = (x & 0x3fffffff) + 1; }
    else if ((int32_t)x < 0) { rx = 2; sx = (uint32_t)(-(int32_t)x); }
    else { rx = 0; sx = x; }
    if ((y >> 30) == 1) { ry = 1; sy = (y & 0x3fffffff) + 1; }
    else if ((int32_t)y < 0) { ry = 2; sy = (uint32_t)(-(int32_t)y); }
    else { ry = 0; sy = y; }
    int r; uint32_t s;
    if (rx == ry) { r = rx; s = sx + sy; }
    else if (sx > sy) { r = rx; s = sx - sy; }
    else if (sy > sx) { r = ry; s = sy - sx; }
    else return 0;
    if (r == 1) return s > (1u << 30) ? 0x80000000u : (0x40000000u | (s - 1));
    if (r == 2) return s > (1u << 30) ? 0x80000000u : (uint32_t)(-(int32_t)s);
    return s >= (1u << 30) ? 0x80000000u : s;
}
static inline uint32_t i1_make(int ray, uint32_t size) {
    if (size == 0) return 0;
    if (ray == 1) return 0x40000000u | (size - 1);
    if (ray == 2) return (uint32_t)(-(int32_t)size);
    return size;
}

/* ---------------- idea 3: separate flag ---------------- */
typedef struct { int32_t v; uint8_t plec; } i3;
static inline i3 i3_add(i3 x, i3 y) {
    if (!(x.plec | y.plec)) { i3 r = {x.v + y.v, 0}; return r; }
    int rx = x.plec ? 1 : (x.v < 0 ? 2 : 0), ry = y.plec ? 1 : (y.v < 0 ? 2 : 0);
    uint32_t sx = x.v < 0 ? (uint32_t)-x.v : (uint32_t)x.v, sy = y.v < 0 ? (uint32_t)-y.v : (uint32_t)y.v;
    int r; uint32_t s;
    if (rx == ry) { r = rx; s = sx + sy; }
    else if (sx > sy) { r = rx; s = sx - sy; }
    else if (sy > sx) { r = ry; s = sy - sx; }
    else { i3 z = {0, 0}; return z; }
    i3 out = { r == 2 ? -(int32_t)s : (int32_t)s, (uint8_t)(r == 1) };
    return out;
}

static uint32_t *ta, *tb, *tc;
static uint32_t *xa, *xb, *xc, *ga, *gb, *gc, *ia, *ib, *ic;
static i3 *pa, *pb, *pc;

static void fill(int plec_percent) {
    for (int i = 0; i < n_elems; i++) {
        for (int k = 0; k < 2; k++) {
            int ray = (int)(rnd() % 100) < plec_percent ? 1 : (rnd() & 1 ? 0 : 2);
            if (plec_percent == 34) ray = (int)(rnd() % 3);
            uint32_t size = (uint32_t)(rnd() % (1u << 20));
            uint32_t *ty = k ? tb : ta, *xs_ = k ? xb : xa, *gs_ = k ? gb : ga, *is_ = k ? ib : ia;
            i3 *ps_ = k ? pb : pa;
            ty[i] = ray == 2 ? (uint32_t)(-(int32_t)size) : size;  /* int32 baseline: plec as + */
            xs_[i] = plec32_make(ray, size, NULL);
            gs_[i] = tag_make((uint32_t)ray, size);
            is_[i] = i1_make(ray, size);
            ps_[i].v = ray == 2 ? -(int32_t)size : (int32_t)size; ps_[i].plec = (uint8_t)(ray == 1);
        }
    }
}

#define time_it(label, body) do {                                       \
    double t0 = now();                                               \
    for (int rep = 0; rep < reps; rep++) { body; sink += out0(); }   \
    double dt = (now() - t0) / ((double)reps * n_elems) * 1e9;             \
    if (!base_set) { base = dt; base_set = 1; }                      \
    printf("  %-8s %6.3f ns/add  (%4.1fx int32)\n", label, dt, dt / base); \
} while (0)

static volatile uint64_t sink;
static uint32_t out0(void) { return tc[n_elems / 2] ^ xc[n_elems / 3] ^ gc[n_elems / 5] ^ ic[n_elems / 7] ^ (uint32_t)pc[n_elems / 11].v; }

int main(void) {
    ta = malloc(n_elems * 4); tb = malloc(n_elems * 4); tc = malloc(n_elems * 4);
    xa = malloc(n_elems * 4); xb = malloc(n_elems * 4); xc = malloc(n_elems * 4);
    ga = malloc(n_elems * 4); gb = malloc(n_elems * 4); gc = malloc(n_elems * 4);
    ia = malloc(n_elems * 4); ib = malloc(n_elems * 4); ic = malloc(n_elems * 4);
    pa = malloc(n_elems * sizeof(i3)); pb = malloc(n_elems * sizeof(i3)); pc = malloc(n_elems * sizeof(i3));
    struct { const char *name; int pct; } loads[] = {{"mixed (1/3 each sign)", 34}, {"mostly ordinary (5% plec)", 5}, {"ordinary only", 0}};
    for (int li = 0; li < 3; li++) {
        fill(loads[li].pct);
        printf("%s\n", loads[li].name);
        double base = 1; int base_set = 0;
        time_it("int32",  for (int i = 0; i < n_elems; i++) tc[i] = ta[i] + tb[i]);
        time_it("thirds", for (int i = 0; i < n_elems; i++) xc[i] = plec32_add(xa[i], xb[i], NULL));
        time_it("tag",    for (int i = 0; i < n_elems; i++) gc[i] = tag_add(ga[i], gb[i]));
        time_it("idea1",  for (int i = 0; i < n_elems; i++) ic[i] = i1_add(ia[i], ib[i]));
        time_it("idea3",  for (int i = 0; i < n_elems; i++) pc[i] = i3_add(pa[i], pb[i]));
    }

    /* summing a whole array: one-at-a-time fold vs the hyperaddition accumulator */
    fill(34);
    printf("summing 1M mixed numbers\n");
    double t0 = now(); uint32_t f = 0;
    for (int rep = 0; rep < 50; rep++) { f = 0; for (int i = 0; i < n_elems; i++) f = plec32_add(f, xa[i], NULL); }
    double tf = (now() - t0) / (50.0 * n_elems) * 1e9;
    t0 = now(); plec_acc acc;
    for (int rep = 0; rep < 50; rep++) { plec_acc_init(&acc); for (int i = 0; i < n_elems; i++) plec_acc_add32(&acc, xa[i]); }
    double ta_ = (now() - t0) / (50.0 * n_elems) * 1e9;
    uint64_t t3[3];
    t0 = now();
    for (int rep = 0; rep < 50; rep++) {           /* same thing with 64-bit totals: vectorizes */
        t3[0] = t3[1] = t3[2] = 0;
        for (int i = 0; i < n_elems; i++) { uint32_t c = xa[i]; int r = plec32_ray(c); t3[r] += c - (uint32_t)r * 0x55555555u; }
    }
    double tv = (now() - t0) / (50.0 * n_elems) * 1e9;
    printf("  fold (left to right)      %6.3f ns/number\n", tf);
    printf("  accumulator (128-bit)     %6.3f ns/number\n", ta_);
    printf("  accumulator (64-bit)      %6.3f ns/number\n", tv);
    sink += f + (uint64_t)acc.t[0] + t3[0];
    return 0;
}
