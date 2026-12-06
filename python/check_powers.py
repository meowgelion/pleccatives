"""
reciprocals, fractions, powers and roots with the cyclic product, checked with
exact rationals.

    python3 check_powers.py

a number is (sign, size) with size a Fraction >= 0, and size 0 always means
('+', 0). the product adds signs as thirds of a turn (+ 0, | 1, - 2) and
multiplies sizes. the lean side is tests/lean_mathlib/pleccative_real/powers.lean.
"""
import os
import sys
import random
from fractions import Fraction as F
from itertools import product

random.seed(11)
SGN = "+|-"
EXP = {"+": 0, "|": 1, "-": 2}
ZERO = ("+", F(0))
ONE = ("+", F(1))
fails = 0
# set PLANT=1 to break the reciprocal's sign on purpose and watch the checks fail
PLANT = os.environ.get("PLANT") == "1"


def ok(c, msg):
    global fails
    print(("  ok  " if c else "  FAIL") + "  " + msg)
    if not c:
        fails += 1


def of(s, a):
    return ZERO if a == 0 else (s, F(a))


def comb(x, y):
    (s, a), (t, b) = x, y
    if s == t:
        return of(s, a + b)
    if b < a:
        return of(s, a - b)
    if a < b:
        return of(t, b - a)
    return ZERO


def smul(s, t):
    return SGN[(EXP[s] + EXP[t]) % 3]


def sinv(s):
    if PLANT:
        return s
    return SGN[(-EXP[s]) % 3]


def mul(x, y):
    return of(smul(x[0], y[0]), x[1] * y[1])


def recip(x):
    return ZERO if x[1] == 0 else of(sinv(x[0]), 1 / x[1])


def dv(x, y):
    return mul(x, recip(y))


def npow(x, n):
    r = ONE
    for _ in range(n):
        r = mul(r, x)
    return r


def spow(s, n):
    return SGN[(EXP[s] * n) % 3]


def rand_num(nonzero=False, small=False):
    top = 6 if small else 40
    while True:
        a = F(random.randint(0, top), random.randint(1, top))
        if a or not nonzero:
            return of(random.choice(SGN), a)


# ---------------------------------------------------------------------------
print("reciprocals")
grid = [of(s, F(p, q)) for s in SGN for p in range(0, 7) for q in range(1, 7)]
grid = sorted(set(grid))
uniq = all(
    [y for y in grid if mul(x, y) == ONE] == ([recip(x)] if recip(x) in grid else [])
    for x in grid if x != ZERO
)
ok(uniq, f"every nonzero x has exactly one y with x·y = +1, and it's 1/x ({len(grid)} numbers)")
ok(recip(of("|", 2)) == of("-", F(1, 2)) and recip(of("-", 2)) == of("|", F(1, 2)),
   "1/|2 = −½ and 1/−2 = |½")
ok(all(recip(recip(x)) == x for x in grid), "1/(1/x) = x")
ok(all(recip(mul(x, y)) == mul(recip(x), recip(y)) for x in grid for y in grid),
   "1/(xy) = (1/x)(1/y)")
ok(recip(comb(of("+", 2), of("|", 1))) != comb(recip(of("+", 2)), recip(of("|", 1))),
   "1/(x ⊙ y) is not 1/x ⊙ 1/y in general")

# ---------------------------------------------------------------------------
print("the product distributes")
ok(all(mul(x, comb(y, z)) == comb(mul(x, y), mul(x, z))
       for x in grid[::5] for y in grid[::3] for z in grid[::3]),
   "x(y ⊙ z) = xy ⊙ xz")

# ---------------------------------------------------------------------------
print("fractions")
N = 40_000
add_ok = eq_ok = True
for _ in range(N):
    a, c = rand_num(), rand_num()
    b, d = rand_num(True), rand_num(True)
    add_ok &= comb(dv(a, b), dv(c, d)) == dv(comb(mul(a, d), mul(b, c)), mul(b, d))
    eq_ok &= (dv(a, b) == dv(c, d)) == (mul(a, d) == mul(b, c))
ok(add_ok, f"a/b ⊙ c/d = (ad ⊙ bc)/(bd)  ({N} random fractions)")
# make sure equal fractions actually come up, so the next line isn't vacuous
hits = 0
pool = [of(s, n) for s in SGN for n in range(0, 7)]
nz = [x for x in pool if x != ZERO]
for a, b, c, d in product(pool, nz, pool, nz):
    e = dv(a, b) == dv(c, d)
    hits += e
    eq_ok &= e == (mul(a, d) == mul(b, c))
ok(eq_ok, f"a/b = c/d exactly when ad = bc  (all small pleccative integers, {hits} equal pairs)")
ok(dv(of("|", 3), of("-", 2)) == of("-", F(3, 2)), "|3 / −2 = −3/2")
ok(dv(of("|", 6), of("|", 2)) == of("+", 3), "|6 / |2 = +3")

# ---------------------------------------------------------------------------
print("whole powers")
ok(all(npow(x, n) == of(spow(x[0], n), x[1] ** n) for x in grid for n in range(10)),
   "(s·a)ⁿ = sⁿ·aⁿ")
ok(npow(of("-", 2), 2) == of("|", 4) and npow(of("|", 2), 3) == of("+", 8),
   "(−2)² = |4 and (|2)³ = +8")
ok(all(npow(x, m + n) == mul(npow(x, m), npow(x, n)) for x in grid[::4] for m in range(5) for n in range(5)),
   "x^(m+n) = x^m · x^n")
def zpow(x, n):
    return npow(x, n) if n >= 0 else recip(npow(x, -n))


ok(all(zpow(x, m + n) == mul(zpow(x, m), zpow(x, n))
       for x in grid[::3] if x != ZERO for m in range(-4, 5) for n in range(-4, 5)),
   "x^(m+n) = x^m · x^n for negative m, n too, with x^(−n) = 1/xⁿ")

# ---------------------------------------------------------------------------
print("roots")
base = [of(s, a) for s in SGN for a in [F(1), F(2), F(3), F(1, 2), F(2, 3)]]
good = True
for n in range(1, 10):
    for y in base:
        size = None
        for r in base:
            if r[1] ** n == y[1]:
                size = r[1]
        if size is None:
            continue
        cands = [of(s, size) for s in SGN]
        roots = [x for x in cands if npow(x, n) == y]
        want = 1 if n % 3 else (3 if y[0] == "+" else 0)
        good &= len(roots) == want
ok(good, "n-th roots: one if 3 ∤ n; if 3 | n, three for positives and none otherwise")
ok([x for x in [of(s, 2) for s in SGN] if npow(x, 2) == of("-", 4)] == [of("|", 2)],
   "√(−4) = |2, and nothing else")
ok(sorted(x for x in [of(s, 2) for s in SGN] if npow(x, 3) == of("+", 8))
   == sorted([of("+", 2), of("|", 2), of("-", 2)]), "∛8 = +2, |2, −2")
ok(not [x for x in [of(s, 2) for s in SGN] if npow(x, 3) == of("|", 8)], "∛(|8) doesn't exist")

# ---------------------------------------------------------------------------
print("rational exponents")
ok(all(spow(s, 3) == "+" for s in SGN), "every sign cubed is +, so |^(1/3) can't exist")
ok(all(spow(spow(s, p * q), q) == spow(s, p)
       for s in SGN for p in range(12) for q in range(1, 12) if q % 3),
   "sign of s^(p/q) is s^(p·q) when 3 ∤ q")
# the exponent law on that subring: s^(r1 + r2) = s^r1 · s^r2
def ssign_rat(s, r):
    return spow(s, (r.numerator * r.denominator) % 3)
rats = [F(p, q) for p in range(-9, 10) for q in range(1, 10) if q % 3]
ok(all(ssign_rat(s, r1 + r2) == smul(ssign_rat(s, r1), ssign_rat(s, r2))
       for s in SGN for r1 in rats[::3] for r2 in rats[::3]),
   "s^(r1 + r2) = s^r1 · s^r2 for denominators prime to 3")

# ---------------------------------------------------------------------------
# test vectors for the rust crate (pleccative-rs, tests/data/powers_vectors.txt):
#   python3 check_powers.py vectors <file>
def iroot(n, k):
    """the exact k-th root of n, by bisection on integers (no floats)"""
    lo, hi = 0, 1
    while hi ** k <= n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** k < n:
            lo = mid + 1
        else:
            hi = mid
    return lo if lo ** k == n else None


def size_root(a, k):
    p, q = iroot(a.numerator, k), iroot(a.denominator, k)
    return None if p is None or q is None else F(p, q)


def exact_roots(y, n):
    """every x on the rays with x^n = y, sorted + | -, found by trying each sign"""
    if n == 0:
        return []
    if y == ZERO:
        return [ZERO]
    r = size_root(y[1], n)
    if r is None:
        return []
    return [of(s, r) for s in SGN if npow(of(s, r), n) == y]


def ratio(x, p, q):
    """x^(p/q): the q-th root of x^p, the positive one if there are three"""
    from math import gcd
    g = gcd(abs(p), q)
    p, q = p // g, q // g
    if x == ZERO and p < 0:
        return None
    y = zpow(x, p)
    rs = exact_roots(y, q)
    if len(rs) == 3:
        rs = [r for r in rs if r[0] == "+"]
    return rs[0] if rs else None


def fmt(x):
    if x is None:
        return "none"
    if x == ZERO:
        return "0"
    a = x[1]
    return x[0] + (str(a.numerator) if a.denominator == 1 else f"{a.numerator}/{a.denominator}")


if len(sys.argv) > 2 and sys.argv[1] == "vectors":
    pool = sorted(set([ZERO] + [of(s, F(p, q)) for s in SGN for p in range(1, 9) for q in range(1, 6)]))
    lines = ["# from pleccatives python/check_powers.py: op, inputs, then the expected answer"]
    for x in pool:
        lines.append(f"recip {fmt(x)} {fmt(recip(x) if x != ZERO else None)}")
        for n in range(-4, 5):
            lines.append(f"powi {fmt(x)} {n} {fmt(None if x == ZERO and n < 0 else zpow(x, n))}")
        for y in pool[::3]:
            lines.append(f"div {fmt(x)} {fmt(y)} {fmt(dv(x, y) if y != ZERO else None)}")
    for s in SGN:
        for b in [F(1), F(2), F(3), F(2, 3), F(1, 2)]:
            for n in range(1, 10):
                y = of(s, b ** n)
                lines.append(f"roots {fmt(y)} {n} " + (",".join(fmt(r) for r in exact_roots(y, n)) or "-"))
            for p in range(-6, 7):
                for q in range(1, 7):
                    x = of(s, b ** 6)
                    lines.append(f"ratio {fmt(x)} {p} {q} {fmt(ratio(x, p, q))}")
    lines.append(f"roots +2 2 -")
    lines.append(f"roots |2 3 -")
    open(sys.argv[2], "w").write("\n".join(lines) + "\n")
    print(f"wrote {len(lines) - 1} vectors to {sys.argv[2]}")

print()
print("all good" if not fails else f"{fails} FAILED")
raise SystemExit(1 if fails else 0)
