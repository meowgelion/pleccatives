"""
Brute-force / numerical double checks for everything claimed in the docs.
Run:  python3 check_all.py
Only needs the standard library. If mpmath and sympy are installed it also
does the high-precision dynamics check.
"""
import cmath
import math
import random
from itertools import product
from math import gcd
from functools import reduce

from arms import *

random.seed(2026)
ok = lambda msg: print("  ok  ", msg)


def section(t):
    print("\n" + t)


# --------------------------------------------------------------------------
section("1. associator")
pts = [zero] + [(s, r) for s in signs for r in range(1, 8)]
bad = 0
for x, y, z in product(pts, repeat=3):
    lhs, rhs = comb(comb(x, y), z), comb(x, comb(y, z))
    three = x[1] and y[1] and z[1] and len({x[0], y[0], z[0]}) == 3
    predicted_fail = bool(three and y[1] < x[1] + z[1])
    assert (lhs != rhs) == predicted_fail, (x, y, z)
    bad += lhs != rhs
ok(f"brackets matter exactly when 3 rays + middle < outer sum ({bad} of {len(pts)**3} triples)")

# (exact rationals on purpose: with floats, (a+b)+c != a+(b+c) sometimes,
#  and you'd be measuring the computer's non-associativity instead of ours)
trials, fails = 200_000, 0
for _ in range(trials):
    x, y, z = [(random.choice(signs), fraction(random.randint(1, 10**6), 10**6)) for _ in range(3)]
    fails += comb(comb(x, y), z) != comb(x, comb(y, z))
print(f"        random real triple fails with freq {fails/trials:.4f}  (claim 5/27 = {5/27:.4f})")
assert abs(fails / trials - 5 / 27) < 0.005
ok("failure probability ≈ 5/27")

# --------------------------------------------------------------------------
section("2. parity is the one thing you can count")
for x, y in product(pts, repeat=2):
    assert comb(x, y)[1] % 2 == (x[1] + y[1]) % 2
ok("size mod 2 respects ⊙")

# --------------------------------------------------------------------------
section("3. hyperaddition")
for _ in range(3000):
    xs = [(random.choice(signs), random.randint(1, 6)) for _ in range(random.randint(1, 5))]
    hyp = hypersum_int(xs)
    assert hyp == hypersum_brute(xs)
    assert brackets(xs) <= hyp                     # soundness
    t = totals(xs)
    units = [(s, 1) for s in signs for _ in range(t[s])]
    if len(units) <= 9:
        assert brackets(units) == hyp              # completeness after splitting
    # ball theorem
    c = balance(xs)
    l, m, s = ranked(t)
    small = t[s]
    k_max = sum(t.values()) + 2
    ball = {p for p in [zero] + [(u, r) for u in signs for r in range(1, k_max)]
            if tdist(p, c) <= small and (tdist(p, c) - small) % 2 == 0}
    assert ball == hyp
    # tug / coalition / balance
    if t[l] >= t[m] + t[s]:
        assert tug(xs) in hyp
    else:
        assert mk(m, t[m] + t[s] - t[l]) in hyp
    assert (balance(xs) in hyp) == (small % 2 == 0)
ok("triangle formula = brute force annihilation")
ok("every bracketing lands in the hypersum")
ok("after splitting into units, bracketings fill the hypersum exactly")
ok("hypersum = ball of radius (smallest total) around Balance, parity-matched")
ok("Tug and Coalition always land inside; Balance does iff smallest total is even")

# 3-element bracketings, distinct rays, sizes a <= b <= c
for a in range(1, 9):
    for b in range(a, 9):
        for c in range(b, 9):
            got = brackets([("+", a), ("-", b), ("|", c)])
            want = {mk("|", c - b + a)}
            want |= {mk("|", c - a - b)} if c >= a + b else {mk("-", a + b - c), mk("+", a + b - c)}
            assert got == want
ok("three numbers on three rays: bracketings give exactly the predicted 2 or 3 values")

for _ in range(1500):
    d = random.randint(2, 4)
    xs = [(random.choice(signs), d * random.randint(1, 3)) for _ in range(random.randint(2, 5))]
    assert all(v[1] % d == 0 for v in brackets(xs))
ok("bracketings never leave the multiples of the gcd (so they can miss hypersum points)")

# the example |5, 4, −4 in three orders
xs = [plec(5), plus(4), minus(4)]
assert comb(comb(plec(5), plus(4)), minus(4)) == minus(3)
assert comb(comb(plus(4), minus(4)), plec(5)) == plec(5)
assert comb(comb(plec(5), minus(4)), plus(4)) == plus(3)
assert {minus(3), plec(5), plus(3)} <= hypersum_int(xs) and balance(xs) == plec(1)
ok("the |5, 4, −4 example: −3, |5, +3 all in the hypersum of (|5, 4, −4); Balance gives |1")

# subtraction as "what do I add to y to get x"
big = [zero] + [(s, r) for s in signs for r in range(1, 25)]
for x in pts:
    for y in pts:
        sols = {z for z in big if comb(y, z) == x}
        if y[1] == 0:
            want = {x}
        elif x[1] and x[0] != y[0]:
            want = {(x[0], x[1] + y[1])}
        elif x[1] and x[1] >= y[1]:
            want = {mk(y[0], x[1] - y[1])}
        else:  # undershoot (or x = 0): one answer on each of the other two rays
            want = {(u, y[1] - x[1]) for u in signs if u != y[0]}
        assert sols == want, (x, y, sols)
assert {z for z in big if comb(plec(1), z) == plec(2)} == {plec(1)}
assert {z for z in big if comb(plec(2), z) == plec(1)} == {plus(1), minus(1)}
ok("subtraction: |2 − |1 = |1 only;  |1 − |2 = ±1;  general rule matches")

# --------------------------------------------------------------------------
section("4. numbers quoted in the compendium")
w = cmath.exp(2j * math.pi / 3)
two_w = cmath.exp(w * math.log(2))
assert abs(two_w - (0.5835 + 0.3994j)) < 1e-4
w_w = cmath.exp(w * (2j * math.pi / 3))
assert abs(w_w - (-math.exp(-math.pi / math.sqrt(3)) * w)) < 1e-12
assert abs(math.exp(-math.pi / math.sqrt(3)) - 0.1630) < 1e-4
ok("2^ω ≈ 0.5835 + 0.3994i,  ω^ω = −e^(−π/√3)·ω ≈ −0.1630ω")


def emul(x, y):  # (a + bω)(c + dω)
    (a, b), (c, d) = x, y
    return (a * c - b * d, a * d + b * c - b * d)


assert emul((3, 1), (3 - 1, -1)) == (7, 0)      # 3 + ω² = 2 − ω
assert emul((4, 1), (3, -1)) == (13, 0)
assert emul((5, 2), (3, -2)) == (19, 0)
one_minus_w = (1, -1)
assert emul((1, 1), emul(one_minus_w, one_minus_w)) == (3, 0)   # −ω² = 1 + ω
ok("Eisenstein factorizations of 7, 13, 19 and 3")

# --------------------------------------------------------------------------
section("5. quadratic dynamics  z -> z² ⊙ c")
r_star = math.sqrt(9 + 6 * math.sqrt(3)) / 4
print(f"        claimed threshold for c = −r or |r :  r* = √(9+6√3)/4 = {r_star:.12f}")
# the 2-step map on the − ray is m -> (m² − r)² + r once m > √r; the orbit from r
# climbs monotonically, so it's bounded iff that map has a fixed point; the
# boundary is the double root, i.e. the discriminant 256 r⁴ − 288 r² − 27 = 0.
assert abs(256 * r_star**4 - 288 * r_star**2 - 27) < 1e-9
ok("r* is the positive root of 256r⁴ − 288r² − 27")


def orbit_bounded(c, steps=20000, cap=50.0):
    z = zero
    for _ in range(steps):
        z = comb(mul(z, z), c)
        if z[1] > cap:
            return False
    return True


for sgn in "-|":
    assert orbit_bounded((sgn, r_star - 1e-3)) and not orbit_bounded((sgn, r_star + 1e-3))
assert orbit_bounded(("+", 0.25)) and not orbit_bounded(("+", 0.26))
ok("simulation agrees on both sides of r* (and 1/4 on the + ray)")
try:
    import sympy as sp
    m, r = sp.symbols("m r", positive=True)
    frac = (m**2 - r)**2 + r - m
    res = sp.factor(sp.resultant(frac, sp.diff(frac, m), m))
    assert sp.simplify(res - (256 * r**4 - 288 * r**2 - 27)) == 0
    assert sp.simplify((256 * r**4 - 288 * r**2 - 27).subs(r, sp.sqrt(9 + 6 * sp.sqrt(3)) / 4)) == 0
    ok("sympy: tangency condition of the fixed point gives exactly that quartic")
except ImportError:
    print("        (sympy not installed, skipped the symbolic part)")

print("\nall good.")
