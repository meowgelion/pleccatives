/*
 * c cross-check for the newer research.
 *
 *   cc -O2 -Wall -Wextra -o research_check research_check.c -lm && ./research_check
 *
 * 1. the fold's stationary law: fold long random lists (k rays, Exp(1) sizes) and
 *    compare the final size with Exp((k-2)/k), for k = 3, 4, 5. two rays keep growing.
 * 2. tropical pleccatives: associativity on every triple of a quarter-size grid,
 *    sets as 64-bit masks.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int fails = 0;
static void ok(int c, const char *msg) {
    printf("  %s  %s\n", c ? "ok  " : "FAIL", msg);
    if (!c) fails++;
}

static uint64_t rng = 0x9E3779B97F4A7C15ULL;
static uint64_t next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static double unif(void) { return ((next() >> 11) + 0.5) / 9007199254740992.0; }
static double expo(void) { return -log(unif()); }

static int cmpd(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

/* fold with k rays: state (ray, size) */
static double fold(int k, int n) {
    int s = 0;
    double a = 0;
    for (int i = 0; i < n; i++) {
        int t = (int)(next() % (uint64_t)k);
        double b = expo();
        if (a == 0 || s == t) { s = t; a += b; }
        else if (a > b) a -= b;
        else { s = t; a = b - a; }
    }
    return a;
}

#define RUNS 200000
static double sizes[RUNS];

static void check_stationary(int k) {
    double lam = (k - 2.0) / k, mean = 0, ks = 0;
    for (int r = 0; r < RUNS; r++) { sizes[r] = fold(k, 300); mean += sizes[r]; }
    mean /= RUNS;
    qsort(sizes, RUNS, sizeof(double), cmpd);
    for (int r = 0; r < RUNS; r++) {
        double d = fabs((r + 1.0) / RUNS - (1 - exp(-lam * sizes[r])));
        if (d > ks) ks = d;
    }
    char msg[200];
    snprintf(msg, sizeof msg, "k = %d rays: fold size is Exp(%d/%d): mean %.4f (want %.4f), KS %.4f over %d runs",
             k, k - 2, k, mean, 1 / lam, ks, RUNS);
    ok(fabs(mean - 1 / lam) < 0.03 && ks < 0.006, msg);
}

/* ------------------------------------------------------------ tropical */
#define Q 13               /* sizes 0, 1/4, ..., 3 */
#define N (3 * Q)
typedef struct { int s, q; } tn;   /* size q/4 */
static tn grid[N];
static int idx(tn x) { return x.q == 0 ? 0 : x.s * Q + x.q; }

static uint64_t tplus(tn x, tn y) {
    if (x.q > y.q) return 1ULL << idx(x);
    if (y.q > x.q) return 1ULL << idx(y);
    if (x.q == 0 || x.s == y.s) return 1ULL << idx(x);
    uint64_t m = (1ULL << idx(x)) | (1ULL << idx(y));
    for (int i = 0; i < N; i++) if (grid[i].q < x.q) m |= 1ULL << idx(grid[i]);
    return m;
}

static uint64_t setplus(uint64_t A, tn z, int left) {
    uint64_t out = 0;
    for (int i = 0; i < N; i++)
        if (A >> idx(grid[i]) & 1) out |= left ? tplus(grid[i], z) : tplus(z, grid[i]);
    return out;
}

static void check_tropical(void) {
    for (int s = 0; s < 3; s++) for (int q = 0; q < Q; q++) { grid[s * Q + q].s = q ? s : 0; grid[s * Q + q].q = q; }
    long bad = 0, n = 0;
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) for (int k = 0; k < N; k++) {
        tn x = grid[i], y = grid[j], z = grid[k];
        if (setplus(tplus(x, y), z, 1) != setplus(tplus(y, z), x, 0)) bad++;
        n++;
    }
    char msg[160];
    snprintf(msg, sizeof msg, "tropical pleccatives associative on every triple of quarter sizes up to 3 (%ld)", n);
    ok(bad == 0, msg);
    tn one = {0, 4}, mone = {1, 4}, pone = {2, 4};
    ok((tplus(one, mone) & 1) && (tplus(one, pone) & 1) && !(tplus(one, one) & 1),
       "tropical: +1 cancels -1 and |1, not itself");
}

int main(void) {
    for (int k = 3; k <= 5; k++) check_stationary(k);
    double m100 = 0, m1600 = 0;
    for (int r = 0; r < 4000; r++) { m100 += fold(2, 100); m1600 += fold(2, 1600); }
    char msg[160];
    snprintf(msg, sizeof msg, "k = 2 (ordinary signs): no stationary law, 16x the steps gives %.2fx the size", m1600 / m100);
    ok(m1600 / m100 > 3.5 && m1600 / m100 < 4.5, msg);
    check_tropical();
    printf(fails ? "\n%d FAILED\n" : "\nall good.\n", fails);
    return fails ? 1 : 0;
}
