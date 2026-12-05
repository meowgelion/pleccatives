"""
checks for the spiral model (lean: models/model_spiral.lean)
    python3 check_spiral.py
s·a sits at ω^j · a^(1 + ik), j = 0, 1, 2 for +, |, −, with k = 2π/ln 2.
"""
import cmath, math, random
ok = lambda m: print("  ok  ", m)
w = cmath.exp(2j * math.pi / 3)
k = 2 * math.pi / math.log(2)
J = {"+": 0, "|": 1, "-": 2}
S = {0: "+", 1: "|", 2: "-"}

def pt(s, a): return w ** J[s] * a * cmath.exp(1j * k * math.log(a))
def twist(z): return z * abs(z) ** (1j * k)

random.seed(9)
# the twist is multiplicative, so the cyclic product is complex multiplication
for _ in range(2000):
    s, t = random.choice("+-|"), random.choice("+-|")
    a, b = random.uniform(0.1, 9), random.uniform(0.1, 9)
    prod_sign = S[(J[s] + J[t]) % 3]
    assert abs(pt(s, a) * pt(t, b) - pt(prod_sign, a * b)) < 1e-9 * a * b
    z1, z2 = complex(random.gauss(0, 3), random.gauss(0, 3)), complex(random.gauss(0, 3), random.gauss(0, 3))
    assert abs(twist(z1 * z2) - twist(z1) * twist(z2)) < 1e-9 * abs(z1 * z2)
ok("cyclic product = complex multiplication of the spiral points (the twist is multiplicative)")

# crossings: + at 2^n, | at 2^(n+2/3), − at 2^(n+1/3) on the positive axis
for s, e in (("+", 0), ("|", 2 / 3), ("-", 1 / 3)):
    for n in range(-3, 4):
        z = pt(s, 2 ** (n + e))
        assert abs(z.imag) < 1e-9 * abs(z) and z.real > 0
ok("crossings of the positive real axis: + at 2ⁿ, | at 2^(n+2/3), − at 2^(n+1/3)")

# the S/H convention can't work on a spiral: |1 × |1 = |1 forces |1 = 1
p1 = pt("|", 1.0)
assert abs(p1 * p1 - p1) > 0.5 and abs(p1 - 1) > 0.5
ok("|1 sits at ω, not 1, so |1 × |1 ≠ |1 here: the cyclic convention is forced")

# addition: snap to the nearest spiral point. commutative, not associative
def snap(z):
    if abs(z) < 1e-12: return ("0", 0.0)
    best = None
    for s in "+-|":
        # solve angle: angle(z) = 2π(j/3 + log2 a) mod 2π, with |z| ≈ a; scan nearby turns
        base = math.log2(abs(z))
        for m in range(-2, 3):
            frac = (cmath.phase(z) / (2 * math.pi) - J[s] / 3) % 1
            la = math.floor(base) + frac + m
            a = 2 ** la
            d = abs(pt(s, a) - z)
            if best is None or d < best[0]: best = (d, s, a)
    return (best[1], best[2])
def add(x, y):
    zx = 0 if x[0] == "0" else pt(*x)
    zy = 0 if y[0] == "0" else pt(*y)
    return snap(zx + zy)
def close(x, y): return x[0] == y[0] and abs(x[1] - y[1]) < 1e-6 * max(1, x[1])
bad = None
for _ in range(500):
    x, y, z = [(random.choice("+-|"), random.uniform(0.5, 4)) for _ in range(3)]
    assert close(add(x, y), add(y, x))
    if not close(add(add(x, y), z), add(x, add(y, z))): bad = (x, y, z); break
assert bad is not None
ok(f"snapped addition is commutative but not associative, e.g. {bad[0][0]}{bad[0][1]:.2f}, {bad[1][0]}{bad[1][1]:.2f}, {bad[2][0]}{bad[2][1]:.2f}")
print("\nall good.")
