/*
 * c cross-check for the real-size add-on (tests/lean_mathlib/).
 *
 *   cc -O2 -Wall -Wextra -o real_check real_check.c && ./real_check
 *
 * sizes are quarters (k/4), which doubles hold exactly, so every comparison
 * here is exact. everything is exhaustive over the grid, no sampling.
 * signs: 0 = +, 1 = -, 2 = |. zero is (0, 0).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int s; double r; } num;

static int fails = 0;
static void ok(int c, const char *msg) {
    printf("  %s  %s\n", c ? "ok  " : "FAIL", msg);
    if (!c) fails++;
}

static num mk(int s, double r) { num x = { r == 0 ? 0 : s, r }; return x; }
static int eq(num a, num b) { return a.s == b.s && a.r == b.r; }

static num comb(num x, num y) {
    if (x.r == 0) return y;
    if (y.r == 0) return x;
    if (x.s == y.s) return mk(x.s, x.r + y.r);
    if (x.r > y.r) return mk(x.s, x.r - y.r);
    if (y.r > x.r) return mk(y.s, y.r - x.r);
    return mk(0, 0);
}

#define Q 25              /* sizes 0, 1/4, ..., 6 */
#define NG (3 * Q)
static num grid[NG];

static void build_grid(void) {
    for (int s = 0; s < 3; s++)
        for (int k = 0; k < Q; k++) grid[s * Q + k] = mk(s, k / 4.0);
}

/* ------------------------------------------------------------ associator */
static void check_assoc(void) {
    long bad = 0, n = 0;
    for (int i = 0; i < NG; i++) for (int j = 0; j < NG; j++) for (int k = 0; k < NG; k++) {
        num x = grid[i], y = grid[j], z = grid[k];
        int three = x.s != y.s && y.s != z.s && x.s != z.s && x.r > 0 && y.r > 0 && z.r > 0;
        int pred = !(three && y.r < x.r + z.r);
        if (eq(comb(comb(x, y), z), comb(x, comb(y, z))) != pred) bad++;
        n++;
    }
    char msg[120];
    snprintf(msg, sizeof msg, "associator theorem, every triple of quarter sizes up to 6 (%ld triples)", n);
    ok(bad == 0, msg);
}

/* ------------------------------------------------------------ hypersum ball */
static int in_hyper(const double p[3], num x) {
    double r[3] = {0, 0, 0};
    if (x.r > 0) r[x.s] = x.r;
    double P = p[0] - r[0], N = p[1] - r[1], R = p[2] - r[2];
    return P + N - R >= 0 && P + R - N >= 0 && N + R - P >= 0;
}

static num balance(const double p[3]) {
    double m = p[0];
    if (p[1] < m) m = p[1];
    if (p[2] < m) m = p[2];
    return comb(comb(mk(0, p[0] - m), mk(1, p[1] - m)), mk(2, p[2] - m));
}

static double tdist(num x, num y) {
    if (x.r == 0 || y.r == 0 || x.s == y.s) return x.r > y.r ? x.r - y.r : y.r - x.r;
    return x.r + y.r;
}

static void check_ball(void) {
    long bad = 0, n = 0;
    for (int a = 0; a <= 16; a++) for (int b = 0; b <= 16; b++) for (int c = 0; c <= 16; c++) {
        double p[3] = { a / 4.0, b / 4.0, c / 4.0 };
        double m = p[0] < p[1] ? p[0] : p[1];
        if (p[2] < m) m = p[2];
        num bl = balance(p);
        if (!in_hyper(p, bl)) bad++;
        for (int i = 0; i < NG; i++) {
            if (in_hyper(p, grid[i]) != (tdist(grid[i], bl) <= m)) bad++;
            n++;
        }
    }
    char msg[160];
    snprintf(msg, sizeof msg, "ball theorem + Balance always reachable, every pile of quarters up to 4 (%ld pairs)", n);
    ok(bad == 0, msg);
}

/* ------------------------------------------------------------ model I */
static const int rot[3] = { 2, 0, 1 };  /* + -> |, - -> +, | -> - */

static void check_i(void) {
    long bad = 0;
    for (int a = 0; a <= 12; a++) for (int b = 0; b <= 12; b++) for (int c = 0; c <= 12; c++) {
        double p[3] = { a / 4.0, b / 4.0, c / 4.0 };
        double m = p[0] < p[1] ? p[0] : p[1];
        if (p[2] < m) m = p[2];
        num bl = balance(p);
        for (int kk = 1; kk <= 8; kk++) {
            double k = kk / 2.0;
            double q[3] = { k * p[0], k * p[1], k * p[2] };
            double mq = q[0] < q[1] ? q[0] : q[1];
            if (q[2] < mq) mq = q[2];
            if (!eq(balance(q), mk(bl.s, k * bl.r)) || mq != k * m) bad++;
        }
        double r[3] = { p[1], p[2], p[0] };
        if (!eq(balance(r), mk(rot[bl.s], bl.r))) bad++;
    }
    ok(bad == 0, "I: scaling piles by k/2 (k = 1..8) and rotating the rays act on (Balance, i*radius)");
}

/* ------------------------------------------------------------ model K */
#define KS 7                  /* integer sizes 0..6 */
#define KN (3 * KS)
static num kg[KN];
static int kidx(num x) { return x.r == 0 ? 0 : x.s * KS + (int)x.r; }

static int third(int s, int t) { return 3 - s - t; }

/* bitset of K's x + y over the grid */
static unsigned long long kplus(num x, num y) {
    if (x.r > y.r) return 1ULL << kidx(x);
    if (y.r > x.r) return 1ULL << kidx(y);
    if (x.r == 0) return 1ULL << 0;
    if (x.s != y.s) return 1ULL << kidx(mk(third(x.s, y.s), x.r));
    unsigned long long m = 0;
    for (int i = 0; i < KN; i++) if (kg[i].r < x.r) m |= 1ULL << kidx(kg[i]);
    return m;
}

static unsigned long long setplus(unsigned long long A, num z, int left) {
    unsigned long long out = 0;
    for (int i = 0; i < KN; i++)
        if (A >> kidx(kg[i]) & 1) out |= left ? kplus(kg[i], z) : kplus(z, kg[i]);
    return out;
}

static unsigned long long k3(num x, num y, num z) {
    double m = x.r;
    if (y.r > m) m = y.r;
    if (z.r > m) m = z.r;
    int sg = -1;  /* -1 is F4's zero */
    num w[3] = { x, y, z };
    for (int i = 0; i < 3; i++)
        if (m > 0 && w[i].r == m) sg = sg < 0 ? w[i].s : (sg == w[i].s ? -1 : third(sg, w[i].s));
    if (sg >= 0) return 1ULL << kidx(mk(sg, m));
    unsigned long long out = 0;
    for (int i = 0; i < KN; i++) if (kg[i].r < m || kg[i].r == 0) out |= 1ULL << kidx(kg[i]);
    return out;
}

static void check_k(void) {
    for (int s = 0; s < 3; s++) for (int k = 0; k < KS; k++) kg[s * KS + k] = mk(s, k);
    long bad = 0;
    for (int i = 0; i < KN; i++) for (int j = 0; j < KN; j++) for (int k = 0; k < KN; k++) {
        num x = kg[i], y = kg[j], z = kg[k];
        unsigned long long L = setplus(kplus(x, y), z, 1);
        unsigned long long R = setplus(kplus(y, z), x, 0);
        if (L != R || L != k3(x, y, z)) bad++;
    }
    for (int i = 0; i < KN; i++) for (int j = 0; j < KN; j++) {
        if (((kplus(kg[i], kg[j]) & 1) != 0) != (kidx(kg[i]) == kidx(kg[j]))) bad++;
    }
    ok(bad == 0, "K: both bracketings = the three-term sum (sizes 0..6), each element its own only negative");
}

int main(void) {
    build_grid();
    check_assoc();
    check_ball();
    check_i();
    check_k();
    printf(fails ? "\n%d FAILED\n" : "\nall good.\n", fails);
    return fails ? 1 : 0;
}
