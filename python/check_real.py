"""
python checks for the real-size add-on (tests/lean_mathlib/), with exact fractions.

    python3 check_real.py

every check uses its own code here, not the lean statements: hypersums are
found by solving the cancellation equations directly, K's sum is computed from
the plain rule (bigger wins, ...) and compared to the three-term formula.
"""
import random
from fractions import Fraction as F
from itertools import product

random.seed(2026)
S = "+-|"
Z = ("+", F(0))
fails = 0


def ok(cond, msg):
    global fails
    if cond:
        print("  ok  ", msg)
    else:
        fails += 1
        print("  FAIL", msg)


def mk(s, r):
    return Z if r == 0 else (s, F(r))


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
    return Z


def rnd_size(den=12, top=36):
    return F(random.randint(0, top), random.randint(1, den))


def rnd_num():
    return mk(random.choice(S), rnd_size())


# ------------------------------------------------------------------ associator
def predicted(x, y, z):
    (s, a), (t, b), (u, c) = x, y, z
    three = len({s, t, u}) == 3 and a > 0 and b > 0 and c > 0
    return not (three and b < a + c)


bad = 0
for _ in range(100000):
    x, y, z = rnd_num(), rnd_num(), rnd_num()
    if (comb(comb(x, y), z) == comb(x, comb(y, z))) != predicted(x, y, z):
        bad += 1
grid = [mk(s, F(k, 2)) for s in S for k in range(7)]
for x, y, z in product(grid, repeat=3):
    if (comb(comb(x, y), z) == comb(x, comb(y, z))) != predicted(x, y, z):
        bad += 1
ok(bad == 0, "associator theorem: 100 000 random fraction triples + every triple on a half-integer grid")

# ------------------------------------------------------------------ hypersums
IDX = {"+": 0, "-": 1, "|": 2}


def in_hyper(p, x):
    """solve p = raw(x) + cancellations; u: +-, v: +|, w: -| ; need u, v, w >= 0"""
    r = [F(0)] * 3
    if x[1] > 0:
        r[IDX[x[0]]] = x[1]
    P, N, Q = (p[i] - r[i] for i in range(3))
    u, v, w = (P + N - Q) / 2, (P + Q - N) / 2, (N + Q - P) / 2
    return u >= 0 and v >= 0 and w >= 0


def balance(p):
    m = min(p)
    return comb(comb(mk("+", p[0] - m), mk("-", p[1] - m)), mk("|", p[2] - m))


def tdist(x, y):
    if x[1] == 0 or y[1] == 0 or x[0] == y[0]:
        return abs(x[1] - y[1])
    return x[1] + y[1]


bad = 0
for _ in range(20000):
    p = [rnd_size() for _ in range(3)]
    x = rnd_num()
    if in_hyper(p, x) != (tdist(x, balance(p)) <= min(p)):
        bad += 1
    if not in_hyper(p, balance(p)):
        bad += 1
ok(bad == 0, "ball theorem: hypersum = ball of radius min(total) around Balance, any order of totals (20 000 piles)")
ok(in_hyper([2, 1, 1], ("+", F(1))), "Balance of (2, 1, 1) is reachable over the reals (it isn't over the integers)")


def rnd_tree(xs):
    if len(xs) == 1:
        return xs[0]
    k = random.randint(1, len(xs) - 1)
    return (rnd_tree(xs[:k]), rnd_tree(xs[k:]))


def ev(t):
    return t if isinstance(t[0], str) else comb(ev(t[0]), ev(t[1]))


bad = 0
for _ in range(5000):
    xs = [rnd_num() for _ in range(random.randint(1, 7))]
    tot = [sum((x[1] for x in xs if x[0] == s and x[1] > 0), F(0)) for s in S]
    if not in_hyper(tot, ev(rnd_tree(xs))):
        bad += 1
ok(bad == 0, "sound: 5000 random lists, random bracketings, the answer is always in the hypersum")

bad = 0
for _ in range(3000):
    p = [rnd_size() for _ in range(3)]
    x = rnd_num()
    if not in_hyper(p, x):
        continue
    r = [F(0)] * 3
    if x[1] > 0:
        r[IDX[x[0]]] = x[1]
    P, N, Q = (p[i] - r[i] for i in range(3))
    u, v, w = (P + N - Q) / 2, (P + Q - N) / 2, (N + Q - P) / 2
    tree = ((((mk("+", u), mk("-", u)), (mk("+", v), mk("|", v))), (mk("-", w), mk("|", w))), x)
    leaves = [mk("+", u), mk("-", u), mk("+", v), mk("|", v), mk("-", w), mk("|", w), x]
    tot = [sum((y[1] for y in leaves if y[0] == s and y[1] > 0), F(0)) for s in S]
    if ev(tree) != x or tot != p:
        bad += 1
ok(bad == 0, "complete: every point of a hypersum is the value of the lean proof's tree")

# ------------------------------------------------------------------ model I
ROT = {"+": "|", "|": "-", "-": "+"}


def icomb(p):
    return (balance(p), min(p))


bad = 0
for _ in range(20000):
    p = [rnd_size() for _ in range(3)]
    k = F(random.randint(1, 30), random.randint(1, 9))
    b, r = icomb(p)
    if icomb([k * q for q in p]) != (mk(b[0], k * b[1]), k * r):
        bad += 1
    if icomb([p[1], p[2], p[0]]) != (mk(ROT[b[0]], b[1]), r):
        bad += 1
ok(bad == 0, "I: (Balance, i*radius) commutes with scaling by any positive fraction and with rotating the rays")
ok(all(icomb([F(r, 3)] * 3) == (Z, F(r, 3)) for r in range(20)), "I: +r, -r, |r -> i*r")

# ------------------------------------------------------------------ model K
THIRD = {frozenset("+-"): "|", frozenset("+|"): "-", frozenset("-|"): "+"}


def kplus(x, y, cand):
    """the plain rule, as a set filtered from candidates"""
    (s, a), (t, b) = x, y
    if a > b:
        return {x}
    if b > a:
        return {y}
    if a == 0:
        return {Z}
    if s != t:
        return {(THIRD[frozenset((s, t))], a)}
    return {c for c in cand if c[1] < a}


def f4add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    return None if p == q else THIRD[frozenset((p, q))]


def k3(x, y, z, cand):
    """the three-term formula: biggest size m, signs at m added in F4"""
    m = max(x[1], y[1], z[1])
    sig = None
    for w in (x, y, z):
        if m > 0 and w[1] == m:
            sig = f4add(sig, w[0])
    if sig is None:
        return {c for c in cand if c[1] < m or c == Z}
    return {(sig, m)}


sizes = [F(k, 2) for k in range(6)]
fine = sorted({mk(s, F(k, 4)) for s in S for k in range(12)})
small = sorted({mk(s, r) for s in S for r in sizes})
bad = 0
for x, y, z in product(small, repeat=3):
    lhs = set().union(*(kplus(v, z, fine) for v in kplus(x, y, fine)))
    rhs = set().union(*(kplus(x, v, fine) for v in kplus(y, z, fine)))
    if not (lhs == rhs == k3(x, y, z, fine)):
        bad += 1
ok(bad == 0, f"K: (x+y)+z = x+(y+z) = three-term sum, all {len(small)**3} triples, sums taken over a finer grid")

bad = 0
for x, y in product(small, repeat=2):
    if (Z in kplus(x, y, fine)) != (x == y):
        bad += 1
    for z in kplus(x, y, fine):
        if z in small and y not in kplus(z, x, fine):
            bad += 1
ok(bad == 0, "K: each element is its own and only negative; reversible")

SM = {("+", t): t for t in S}
SM.update({(t, "+"): t for t in S})
SM.update({("|", "|"): "-", ("|", "-"): "+", ("-", "|"): "+", ("-", "-"): "|"})


def kmul(a, x):
    return mk(SM[(a[0], x[0])], a[1] * x[1])


bad = 0
mults = [mk(s, r) for s in S for r in (F(1, 2), F(1), F(3, 2), F(2))] + [Z]
for a in mults:
    for x, y in product(small, repeat=2):
        for t in kplus(x, y, fine):
            if kmul(a, t) not in kplus(kmul(a, x), kmul(a, y), [kmul(a, c) for c in fine]):
                bad += 1
ok(bad == 0, "K: multiplying by any element (sizes scale, signs turn) maps sums into sums")
ok(Z not in kplus(("+", F(1)), ("|", F(1)), fine) and Z not in kplus(("+", F(1)), ("-", F(1)), fine),
   "K: +1 cancels neither |1 nor -1 (turn_never_cancels); +1 + +1 contains 0 (so -1 = 1)")

# ------------------------------------------------------------------ V and F4
V = [None] + [(n, j) for n in (0, 1) for j in range(3)]


def vadd(x, y):
    if x is None:
        return {y}
    if y is None:
        return {x}
    if x[1] == y[1]:
        return {x} if x[0] == y[0] else set(V)
    return {x, y}


def vmul(x, y):
    return None if x is None or y is None else ((x[0] + y[0]) % 2, (x[1] + y[1]) % 3)


def vneg(x):
    return None if x is None else (1 - x[0], x[1])


def sset(A, z):
    return set().union(*(vadd(a, z) for a in A))


def setz(x, B):
    return set().union(*(vadd(x, b) for b in B))


okv = all(sset(vadd(x, y), z) == setz(x, vadd(y, z)) for x, y, z in product(V, repeat=3))
okv &= all((None in vadd(x, y)) == (y == vneg(x)) for x, y in product(V, repeat=2))
okv &= all((z in vadd(x, y)) == (y in vadd(z, vneg(x))) for x, y, z in product(V, repeat=3))
okv &= all({vmul(a, t) for t in vadd(x, y)} <= vadd(vmul(a, x), vmul(a, y)) for a, x, y in product(V, repeat=3))
ok(okv, "V: associative, unique negatives, reversible, distributive (all 7-element triples)")
w, one = (0, 1), (0, 0)
ok(None not in vadd(one, w) and None not in vadd(one, vmul(w, w)), "V: the turn never cancels 1")
six = [one, w, vmul(w, w), vneg(one), vmul(vneg(one), w), vmul(vneg(one), vmul(w, w))]
ok(len(set(six)) == 6, "V: -1 is a new sign, and +-1, +-w, +-w^2 are six different signs")

print("\nall good." if fails == 0 else f"\n{fails} FAILED")
raise SystemExit(1 if fails else 0)
