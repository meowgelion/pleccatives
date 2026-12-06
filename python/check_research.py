"""
python checks for the newer research: tropical pleccatives with real sizes, where
random bracketings land, and calculus on the arms.

    python3 check_research.py          (needs sympy)
"""
import math
import random
from fractions import Fraction as F
from itertools import permutations, product

import sympy as sp

random.seed(11)
S = "+-|"
Z = ("+", F(0))
fails = 0


def ok(c, msg):
    global fails
    print(("  ok  " if c else "  FAIL") + "  " + msg)
    if not c:
        fails += 1


def mk(s, r):
    return ("+", r * 0) if r == 0 else (s, r)


def comb(x, y):
    (s, a), (t, b) = x, y
    if a == 0:
        return y
    if b == 0:
        return x
    if s == t:
        return (s, a + b)
    if a > b:
        return mk(s, a - b)
    if b > a:
        return mk(t, b - a)
    return ("+", a * 0)


def tdist(x, y):
    if x[1] == 0 or y[1] == 0 or x[0] == y[0]:
        return abs(x[1] - y[1])
    return x[1] + y[1]


def bal(p):
    m = min(p)
    return comb(comb(mk("+", p[0] - m), mk("-", p[1] - m)), mk("|", p[2] - m))


# ================================================================ tropical pleccatives
def tplus(x, y, cand):
    (s, a), (t, b) = x, y
    if a > b:
        return {x}
    if b > a:
        return {y}
    if a == 0 or s == t:
        return {x}
    return {x, y} | {c for c in cand if c[1] < a}


def closed(xs, cand):
    """the closed form from lean's tsum_iff: top size m, rays T reaching it"""
    m = max(x[1] for x in xs)
    if m == 0:
        return {Z}
    T = {x[0] for x in xs if x[1] == m}
    if len(T) == 1:
        return {(T.pop(), m)}
    return {(s, m) for s in T} | {c for c in cand if c[1] < m}


grid = sorted({mk(s, F(k, 2)) for s in S for k in range(6)})
fine = sorted({mk(s, F(k, 4)) for s in S for k in range(12)})
bad = 0
for x, y, z in product(grid, repeat=3):
    L = set().union(*(tplus(v, z, fine) for v in tplus(x, y, fine)))
    R = set().union(*(tplus(x, v, fine) for v in tplus(y, z, fine)))
    if not (L == R == closed([x, y, z], fine)):
        bad += 1
ok(bad == 0, f"tropical: (x+y)+z = x+(y+z) = closed form (top size + rays at the top), all {len(grid)**3} grid triples")
bad = 0
for _ in range(400):
    xs = [random.choice(grid) for _ in range(random.randint(1, 5))]
    acc = {Z}
    for x in xs:
        acc = set().union(*(tplus(a, x, fine) for a in acc))
    if acc != closed(xs, fine):
        bad += 1
ok(bad == 0, "tropical: the closed form for lists of 1..5 terms (lean's tsum_iff)")
one = ("+", F(1))
ok(Z in tplus(one, ("-", F(1)), fine) and Z in tplus(one, ("|", F(1)), fine)
   and Z not in tplus(one, one, fine), "tropical: +1 cancels -1 and |1 but not itself (two_cancellers)")

# ================================================================ random bracketings
# n = 3 on three rays: both bracketings, every order, land on the sphere
bad = tot = 0
for _ in range(4000):
    a, b, c = (F(random.randint(1, 40), random.randint(1, 7)) for _ in range(3))
    for xs in permutations([("+", a), ("-", b), ("|", c)]):
        B, r = bal([a, b, c]), min(a, b, c)
        for res in (comb(comb(xs[0], xs[1]), xs[2]), comb(xs[0], comb(xs[1], xs[2]))):
            tot += 1
            bad += tdist(res, B) != r
ok(bad == 0, f"three numbers on three rays land exactly on the sphere ({tot} bracketings, lean's three_on_sphere)")

# the stationary law of the left fold: symbolic check of the density equation
x, u = sp.symbols("x u", positive=True)
good = True
for k in (3, 4, 5, 8):
    lam = sp.Rational(k - 2, k)
    f = lambda t: lam * sp.exp(-lam * t)
    same = sp.integrate(f(x - u) * sp.exp(-u), (u, 0, x))                              # a + E
    other = sp.integrate(f(x + u) * sp.exp(-u), (u, 0, sp.oo)) + \
        sp.integrate(f(u) * sp.exp(-(u + x)), (u, 0, sp.oo))                          # |a - E|
    lhs = sp.Rational(1, k) * same + sp.Rational(k - 1, k) * other
    good &= sp.simplify(lhs - f(x)) == 0
ok(good, "sympy: Exp((k-2)/k) is carried to itself by one fold step, for k = 3, 4, 5, 8 rays")


def fold(xs):
    acc = ("+", 0.0)
    for t in xs:
        acc = comb(acc, t)
    return acc


sizes = []
for _ in range(3000):
    sizes.append(fold([(random.choice(S), random.expovariate(1)) for _ in range(400)])[1])
sizes.sort()
ks = max(abs((i + 1) / len(sizes) - (1 - math.exp(-s / 3))) for i, s in enumerate(sizes))
ok(ks < 0.03 and abs(sum(sizes) / len(sizes) - 3) < 0.2,
   f"simulation: folding 400 random numbers, the size is Exp(1/3) (KS {ks:.3f}, mean {sum(sizes)/len(sizes):.2f})")

# two signs never settle: same fold with only + and - grows like sqrt(n)
m100 = sum(fold([(random.choice("+-"), random.expovariate(1)) for _ in range(100)])[1] for _ in range(800)) / 800
m1600 = sum(fold([(random.choice("+-"), random.expovariate(1)) for _ in range(1600)])[1] for _ in range(200)) / 200
ok(2.5 < m1600 / m100 < 5.5, f"with only two signs the running total keeps growing (x16 steps -> x{m1600/m100:.1f} size, ~4 = sqrt 16)")

# ================================================================ calculus on the arms
def riemann_pile(f, a, b, n):
    """f(t) -> (sign, size); the pile of all the slices f(t_i) dt"""
    h = (b - a) / n
    p = {s: 0.0 for s in S}
    for i in range(n):
        s, r = f(a + (i + 0.5) * h)
        p[s] += r * h
    return [p["+"], p["-"], p["|"]]


def ordered(f, a, b, n):
    h = (b - a) / n
    acc = ("+", 0.0)
    for i in range(n):
        s, r = f(a + (i + 0.5) * h)
        acc = comb(acc, (s, r * h))
    return acc


# a continuous function that never hits 0 stays on one ray: radius 0
f1 = lambda t: ("|", 1 + t * t)
ok(min(riemann_pile(f1, 0, 1, 1000)) == 0, "continuous and never 0: one ray, radius 0, single-valued integral (lean's radius_zero)")

# three rays, joined continuously through 0: + then - then |, each a hump
def f3(t):
    if t < 1 / 3:
        return ("+", math.sin(3 * math.pi * t))
    if t < 2 / 3:
        return ("-", math.sin(3 * math.pi * (t - 1 / 3)))
    return ("|", 2 * math.sin(3 * math.pi * (t - 2 / 3)))


exact = [2 / (3 * math.pi), 2 / (3 * math.pi), 4 / (3 * math.pi)]
p = riemann_pile(f3, 0, 1, 200000)
ok(all(abs(p[i] - exact[i]) < 1e-8 for i in range(3)),
   "riemann piles converge to the ray integrals 2/3pi, 2/3pi, 4/3pi")
o = ordered(f3, 0, 1, 200000)
r = min(exact)
B = bal(exact)
ok(abs(tdist(o, B) - r) < 1e-6 and o[0] == "|" and abs(o[1] - 4 / (3 * math.pi)) < 1e-6,
   f"the ordered integral (left fold) converges to |4/3pi, on the sphere of the integral ball (radius {r:.4f})")
print("\nall good." if fails == 0 else f"\n{fails} FAILED")
raise SystemExit(1 if fails else 0)
