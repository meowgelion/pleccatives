"""
polynomials over K: roots and multiplicities, computed from the definitions.

    python3 check_poly_k.py            (writes poly_k_cases.gp and poly_k_cases.g too)

an element of K is None (zero) or (sign, e), meaning size 2**e. sizes multiply, so
exponents add. K's addition (bigger wins, equal sizes on different rays give the
third ray, equal on the same ray give anything smaller) is done on a finite window
of exponents, wide enough that nothing below it matters.

multiplicity is baker–lorscheid's: mult_a(p) = 0 if 0 is not in p(a), otherwise
1 + max mult_a(q) over all q with p in (T - a) q. it's computed here by searching
every q. gunn's theorem for tropical extensions predicts it equals the multiplicity
of sign(a) as a root of the initial form of p at size |a|, a polynomial over F4.
this script checks that, and writes the cases out so pari and gap can redo the F4
side with their own factoring.
"""
import random
from functools import lru_cache
from itertools import product

random.seed(7)
SIGNS = "+|-"
EMIN, EMAX = -14, 10
fails = 0


def ok(c, msg):
    global fails
    print(("  ok  " if c else "  FAIL") + "  " + msg)
    if not c:
        fails += 1


THIRD = {frozenset("+|"): "-", frozenset("+-"): "|", frozenset("|-"): "+"}
EXP = {"+": 0, "|": 1, "-": 2}
SGN = "+|-"


def smul(s, t):
    return SGN[(EXP[s] + EXP[t]) % 3]


def kmul(x, y):
    if x is None or y is None:
        return None
    return (smul(x[0], y[0]), x[1] + y[1])


def below(e):
    """everything of exponent < e inside the window, plus zero"""
    return frozenset([None] + [(s, f) for s in SIGNS for f in range(EMIN, min(e, EMAX + 1))])


@lru_cache(maxsize=None)
def kadd(x, y):
    if x is None:
        return frozenset([y])
    if y is None:
        return frozenset([x])
    if x[1] > y[1]:
        return frozenset([x])
    if y[1] > x[1]:
        return frozenset([y])
    if x[0] != y[0]:
        return frozenset([(THIRD[frozenset((x[0], y[0]))], x[1])])
    return below(x[1])


def hsum(terms):
    acc = frozenset([None])
    for t in terms:
        acc = frozenset().union(*(kadd(a, t) for a in acc))
    return acc


def is_root(p, a):
    return None in hsum([kmul(c, kpow(a, i)) for i, c in enumerate(p)])


def kpow(a, i):
    r = ("+", 0)
    for _ in range(i):
        r = kmul(r, a)
    return r


@lru_cache(maxsize=None)
def mult(p, a):
    """baker–lorscheid multiplicity of a as a root of p (coefficients low to high)"""
    if not is_root(p, a):
        return 0
    n = len(p) - 1
    if n == 0:
        return 0
    best = 0
    # q has degree n-1; q[n-1] = c_n, q[i-1] in c_i + a*q[i], and c_0 = a*q[0]   (-a = a in K)
    def search(i, q):
        nonlocal best
        if i == 0:
            if p[0] == kmul(a, q[0]):
                qq = tuple(q)
                while len(qq) > 1 and qq[-1] is None:
                    qq = qq[:-1]
                best = max(best, mult(qq, a))
            return
        for cand in kadd(p[i], kmul(a, q[i])):
            q[i - 1] = cand
            search(i - 1, q)
    q = [None] * n
    q[n - 1] = p[n]
    search(n - 1, q)
    return 1 + best


# ---------------------------------------------------------------- F4 side (our own)
# F4 = {0, 1, w, w^2}: encode 0 as None, w^j as j. sign s <-> w^EXP[s]
def f4add(x, y):
    if x is None:
        return y
    if y is None:
        return x
    if x == y:
        return None
    return 3 - x - y  # 1 + w = w^2 etc: the third one


def f4mul(x, y):
    return None if x is None or y is None else (x + y) % 3


def initial_form(p, a):
    e = a[1]
    vals = [c[1] + i * e if c is not None else None for i, c in enumerate(p)]
    top = max(v for v in vals if v is not None)
    return [EXP[c[0]] if c is not None and vals[i] == top else None for i, c in enumerate(p)]


def f4_root_mult(f, r):
    """multiplicity of r as a root of f over F4, by synthetic division"""
    f = list(f)
    m = 0
    while any(c is not None for c in f):
        # evaluate
        acc = None
        for c in reversed(f):
            acc = f4add(f4mul(acc, r) if acc is not None else None, c)
        if acc is not None:
            return m
        # divide by (X - r) = (X + r)
        n = len(f) - 1
        qd = [None] * n
        carry = None
        for i in range(n, 0, -1):
            carry = f4add(f[i], f4mul(carry, r) if carry is not None else None)
            qd[i - 1] = carry
        f = qd
        m += 1
    return m


def rnd_coef(allow_zero=True):
    if allow_zero and random.random() < 0.25:
        return None
    return (random.choice(SIGNS), random.randint(-2, 2))


cases = []
bad = bad_root = 0
roots_seen = mult_gt1 = 0
polys = []
for n in (1, 2, 3):
    for _ in range({1: 200, 2: 400, 3: 250}[n]):
        p = tuple(rnd_coef() for _ in range(n)) + (rnd_coef(False),)
        polys.append(p)
# a few with repeated roots on purpose: (x + a)^k over K is multivalued, so build
# them from F4 cubes at one size
polys += [(("+", 0), None, None, ("+", 0)), (("+", 0), ("+", 0), ("+", 0), ("+", 0)),
          (("|", 0), ("+", 0), ("-", 0), ("+", 0)), (("+", 2), ("+", 1), ("+", 0))]
alphas = [(s, e) for s in SIGNS for e in range(-3, 4)]
for p in polys:
    for a in alphas:
        m = mult(p, a)
        g = f4_root_mult(initial_form(p, a), EXP[a[0]])
        if m != g:
            bad += 1
        if (m > 0) != is_root(p, a):
            bad_root += 1
        if m > 0:
            roots_seen += 1
            mult_gt1 += m > 1
            cases.append((p, a, m))
ok(bad == 0, f"baker–lorscheid multiplicity over K = F4 multiplicity of the sign in the initial form "
             f"({len(polys)} polynomials x {len(alphas)} points, {roots_seen} roots, {mult_gt1} with mult > 1)")

# the criterion proved in lean: root iff the top signs cancel in F4
bad = 0
for p in polys:
    for a in alphas:
        inf = initial_form(p, a)
        tot = None
        for i, c in enumerate(inf):
            if c is not None:
                tot = f4add(tot, f4mul(c, (EXP[a[0]] * i) % 3))
        if (tot is None) != is_root(p, a):
            bad += 1
ok(bad == 0, "root criterion (lean's root_iff): a is a root iff the top terms' signs add to 0 in F4")

ok(all(is_root(((("+", 0), None, None, ("+", 0))), (s, 0)) for s in SIGNS)
   and not any(is_root(((("+", 0), None, None, ("+", 0))), (s, e)) for s in SIGNS for e in (-1, 1)),
   "x^3 + 1: roots are exactly +1, |1, -1 (lean's cube_roots_of_one)")


# newton bound: at each size, the multiplicities add up to at most the edge length
bad = 0
for p in polys:
    for e in range(-3, 4):
        tot = sum(mult(p, (s, e)) for s in SIGNS)
        inf = initial_form(p, (SIGNS[0], e))
        idx = [i for i, c in enumerate(inf) if c is not None]
        if tot > idx[-1] - idx[0]:
            bad += 1
ok(bad == 0, "at each size, total multiplicity <= length of that newton polygon edge")

# write the cases for pari and gap: [coeffs as [sign index, exp] or 0], [sign, exp], mult
def gp_coef(c):
    return "0" if c is None else f"[{EXP[c[0]]},{c[1]}]"


with open("../tests/pari/poly_k_cases.gp", "w") as f:
    f.write("\\\\ written by python/check_poly_k.py: [coefficients, root, multiplicity]\n")
    f.write("\\\\ a coefficient is 0 or [j, e] meaning w^j * 2^e\n")
    f.write("cases = [" + ", ".join(
        f"[[{','.join(gp_coef(c) for c in p)}], [{EXP[a[0]]},{a[1]}], {m}]" for p, a, m in cases) + "];\n")
with open("../tests/gap/poly_k_cases.g", "w") as f:
    f.write("# written by python/check_poly_k.py: [coefficients, root, multiplicity]\n")
    f.write("cases := [" + ",\n  ".join(
        f"[[{','.join(gp_coef(c) for c in p)}], [{EXP[a[0]]},{a[1]}], {m}]" for p, a, m in cases) + "];\n")
print(f"  wrote {len(cases)} root cases for pari and gap")

print("\nall good." if fails == 0 else f"\n{fails} FAILED")
raise SystemExit(1 if fails else 0)
