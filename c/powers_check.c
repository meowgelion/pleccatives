/*
 * c cross-check for reciprocals, fractions, powers and roots (cyclic product).
 *
 *   cc -O2 -Wall -Wextra -o powers_check powers_check.c && ./powers_check
 *
 * sizes are exact fractions p/q in lowest terms (64-bit, small enough that
 * nothing overflows). signs: 0 = +, 1 = |, 2 = -, and the product adds them
 * mod 3. zero is (0, 0/1). everything is exhaustive over small grids.
 */
#include <stdio.h>
#include <stdint.h>

typedef struct { int s; int64_t p, q; } num;

static int fails = 0;
static void ok(int c, const char *msg) {
    printf("  %s  %s\n", c ? "ok  " : "FAIL", msg);
    if (!c) fails++;
}

static int64_t gcd(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    while (b) { int64_t t = a % b; a = b; b = t; }
    return a;
}
static num mk(int s, int64_t p, int64_t q) {
    num x;
    if (p == 0) { x.s = 0; x.p = 0; x.q = 1; return x; }
    int64_t g = gcd(p, q);
    x.s = ((s % 3) + 3) % 3; x.p = p / g; x.q = q / g;
    return x;
}
static int eq(num a, num b) { return a.s == b.s && a.p == b.p && a.q == b.q; }
/* compare sizes a.p/a.q and b.p/b.q */
static int cmp(num a, num b) {
    int64_t l = a.p * b.q, r = b.p * a.q;
    return (l > r) - (l < r);
}
static num comb(num x, num y) {
    if (x.p == 0) return y;
    if (y.p == 0) return x;
    if (x.s == y.s) return mk(x.s, x.p * y.q + y.p * x.q, x.q * y.q);
    int c = cmp(x, y);
    if (c > 0) return mk(x.s, x.p * y.q - y.p * x.q, x.q * y.q);
    if (c < 0) return mk(y.s, y.p * x.q - x.p * y.q, x.q * y.q);
    return mk(0, 0, 1);
}
static num mul(num x, num y) { return mk(x.s + y.s, x.p * y.p, x.q * y.q); }
static num recip(num x) { return x.p == 0 ? x : mk(-x.s, x.q, x.p); }
static num dv(num x, num y) { return mul(x, recip(y)); }
static num npow(num x, int n) {
    num r = mk(0, 1, 1);
    for (int i = 0; i < n; i++) r = mul(r, x);
    return r;
}

#define NS 22
static num small[NS]; /* zero and the pleccative integers ±1..±7 on each ray */

int main(void) {
    int n = 0;
    small[n++] = mk(0, 0, 1);
    for (int s = 0; s < 3; s++)
        for (int k = 1; k <= 7; k++) small[n++] = mk(s, k, 1);

    /* reciprocals: over all p/q with 1 <= p, q <= 8 */
    int good = 1;
    num g[3 * 64];
    int ng = 0;
    for (int s = 0; s < 3; s++)
        for (int p = 1; p <= 8; p++)
            for (int q = 1; q <= 8; q++)
                if (gcd(p, q) == 1) g[ng++] = mk(s, p, q); /* each fraction once */
    for (int i = 0; i < ng; i++) {
        int count = 0, hit = 0;
        for (int j = 0; j < ng; j++)
            if (eq(mul(g[i], g[j]), mk(0, 1, 1))) { count++; hit |= eq(g[j], recip(g[i])); }
        good &= count == 1 && hit;
    }
    ok(good, "every nonzero x has exactly one y with xy = +1, and it's 1/x");
    ok(eq(recip(mk(1, 2, 1)), mk(2, 1, 2)) && eq(recip(mk(2, 2, 1)), mk(1, 1, 2)),
       "1/|2 = -1/2 and 1/-2 = |1/2");

    /* distributivity, all small triples of fractions */
    good = 1;
    for (int i = 0; i < ng; i += 3)
        for (int j = 0; j < ng; j += 2)
            for (int k = 0; k < ng; k += 2)
                good &= eq(mul(g[i], comb(g[j], g[k])), comb(mul(g[i], g[j]), mul(g[i], g[k])));
    ok(good, "x(y + z) = xy + xz");

    /* fractions: every a/b, c/d with a, b, c, d small pleccative integers */
    int add_ok = 1, eq_ok = 1, eqs = 0;
    for (int a = 0; a < NS; a++)
        for (int b = 1; b < NS; b++)
            for (int c = 0; c < NS; c++)
                for (int d = 1; d < NS; d++) {
                    num A = small[a], B = small[b], C = small[c], D = small[d];
                    add_ok &= eq(comb(dv(A, B), dv(C, D)), dv(comb(mul(A, D), mul(B, C)), mul(B, D)));
                    int e = eq(dv(A, B), dv(C, D));
                    eqs += e;
                    eq_ok &= e == eq(mul(A, D), mul(B, C));
                }
    ok(add_ok, "a/b + c/d = (ad + bc)/(bd) for all small pleccative integers");
    printf("        (%d equal pairs of fractions among %d)\n", eqs, NS * (NS - 1) * NS * (NS - 1));
    ok(eq_ok, "a/b = c/d exactly when ad = bc");
    ok(eq(dv(mk(1, 3, 1), mk(2, 2, 1)), mk(2, 3, 2)), "|3 / -2 = -3/2");

    /* powers */
    good = 1;
    for (int i = 0; i < ng; i++)
        for (int e = 0; e <= 6; e++) {
            int64_t p = 1, q = 1;
            for (int t = 0; t < e; t++) { p *= g[i].p; q *= g[i].q; }
            good &= eq(npow(g[i], e), mk(g[i].s * e, p, q));
        }
    ok(good, "(s a)^n = s^n a^n");

    /* roots: y = s * b^n; count the x on the three rays with x^n = y */
    good = 1;
    for (int e = 1; e <= 9; e++)
        for (int s = 0; s < 3; s++)
            for (int b = 1; b <= 3; b++) {
                num y = npow(mk(0, b, 1), e);
                y = mk(s, y.p, y.q);
                int count = 0;
                for (int t = 0; t < 3; t++) count += eq(npow(mk(t, b, 1), e), y);
                int want = e % 3 ? 1 : (s == 0 ? 3 : 0);
                good &= count == want;
            }
    ok(good, "n-th roots: one if 3 does not divide n; else three for positives, none otherwise");

    printf(fails ? "\n%d FAILED\n" : "\nall good\n", fails);
    return fails != 0;
}
