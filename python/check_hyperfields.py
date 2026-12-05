"""
Checks for docs/09-hyperfields-and-tropical.md
    python3 check_hyperfields.py
"""
import random
from itertools import product
from arms import *

ok = lambda m: print("  ok  ", m)
sig = "+-|"

# ---------------------------------------------------------------- triangle hyperfield
pts = [zero] + [(s, r) for s in sig for r in range(1, 9)]
for x, y in product(pts, repeat=2):
    a, b, c = x[1], y[1], comb(x, y)[1]
    assert abs(a - b) <= c <= a + b
ok("|x + y| is always in Viro's triangle sum |x| ⊞ |y|")

# ---------------------------------------------------------------- associator defect
for a, b, c in product(range(0, 10), repeat=3):
    d = tdist(comb(comb(plus(a), minus(b)), plec(c)), comb(plus(a), comb(minus(b), plec(c))))
    assert d == 2 * max(0, min(a, b, c, a + c - b))
ok("associator defect = 2·min(a, b, c, a + c − b)  (0 when b ≥ a + c)")

# ---------------------------------------------------------------- tropical versions
def elems(k_max):
    return [zero] + [(s, r) for s in sig for r in range(1, k_max + 1)]


def trop(two_signs_only):
    def add(x, y):
        (s, a), (t, b) = x, y
        if a == 0: return {y}
        if b == 0: return {x}
        if a != b: return {x if a > b else y}
        if s == t: return {x}
        lower = {(u, r) for u in ((s, t) if two_signs_only else sig) for r in range(1, a)}
        return {zero, (s, a), (t, a)} | lower
    return add


def assoc_failures(add, k_max):
    bad = 0
    for x, y, z in product(elems(k_max), repeat=3):
        lhs = set().union(*(add(w, z) for w in add(x, y)))
        rhs = set().union(*(add(x, w) for w in add(y, z)))
        bad += lhs != rhs
    return bad


assert assoc_failures(trop(True), 3) > 0
ok("naive dequantization (leftovers only on the two fighting rays) is NOT associative")
for k_max in range(1, 8):
    assert assoc_failures(trop(False), k_max) == 0
ok("tropical pleccatives (ties leave anything smaller, any ray) are associative, sizes ≤ 7")

# dequantization: (a^(1/h) ± b^(1/h))^h -> bigger one wins as h -> 0
def arms_h(x, y, h):
    (s, a), (t, b) = x, y
    a_big, b_big = a ** (1 / h), b ** (1 / h)
    if s == t: return (s, (a_big + b_big) ** h)
    return (s, (a_big - b_big) ** h) if a_big > b_big else (t, (b_big - a_big) ** h)

r = arms_h(("+", 3.0), ("|", 2.0), 0.01)
assert r[0] == "+" and abs(r[1] - 3) < 1e-9
r = arms_h(("+", 3.0), ("+", 2.0), 0.01)
assert abs(r[1] - 3) < 1e-9
ok("Maslov-style dequantization of the Arms: the bigger size just wins (max), as h → 0")

# ---------------------------------------------------------------- tropical line
def hilbert(x, y):
    d = [a - b for a, b in zip(x, y)]
    return max(d) - min(d)

random.seed(1)
for _ in range(300):
    p = [random.randint(0, 12) for _ in range(3)]
    big, mid, small = sorted(p, reverse=True)
    grid = [k / 4 for k in range(0, 4 * 30)]
    best = min(hilbert(p, [a if j == i else 0 for j in range(3)]) for i in range(3) for a in grid)
    assert abs(best - (mid - small)) < 1e-9
    l = p.index(big)
    bal = [big - mid if j == l else 0 for j in range(3)]
    assert abs(hilbert(p, bal) - (mid - small)) < 1e-9
ok("the Arms = min-tropical line in R³/R(1,1,1); a pile is at Hilbert distance M − S from it")
ok("and Balance is one of the nearest points")

print("\nall good.")
