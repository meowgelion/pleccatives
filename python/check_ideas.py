"""
checks for docs/ideas.md
    python3 check_ideas.py
"""
import random, cmath, math
from itertools import product

ok = lambda m: print("  ok  ", m)
w = cmath.exp(2j * math.pi / 3)


def cmul(x, y):  # (a, b, c) = a·i + b·p + c·p²
    a, b, c = x; d, e, f = y
    return (a * d + b * f + c * e, a * e + b * d + c * f, a * f + b * e + c * d)


def cadd(x, y): return tuple(u + v for u, v in zip(x, y))
def mass(x): return x[0] + x[1] + x[2]
def plane(x): return x[0] + x[1] * w + x[2] * w * w


# 1. the order-3 exponential solves y''' = y, with the three parts rotating under d/dt
h = 1e-4
def parts(t): return [sum(t**k / math.factorial(k) for k in range(j, 60, 3)) for j in range(3)]
for t in (0.3, 1.0, 2.5):
    d = [(u - v) / (2 * h) for u, v in zip(parts(t + h), parts(t - h))]
    p = parts(t)
    assert all(abs(d[j] - p[(j - 1) % 3]) < 1e-6 for j in range(3))
ok("d/dt of (a, b, c) is (c, a, b): each part solves y''' = y")

# 2. units of the integer circulant ring are just ±1, ±|1, ±(−1)  (higman)
units = [x for x in product(range(-6, 7), repeat=3)
         if any(cmul(x, y) == (1, 0, 0) for y in product(range(-6, 7), repeat=3))]
assert sorted(units) == sorted([(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 0), (0, -1, 0), (0, 0, -1)])
ok("integer piles you can divide by: only the six signed units (searched |coeffs| ≤ 6)")

# 3. mandelbrot in the matrix model splits into a real part and a complex part
def bounded(c, n=300):
    z = (0.0, 0.0, 0.0)
    for _ in range(n):
        z = cadd(cmul(z, z), c)
        if max(abs(v) for v in z) > 1e6: return False
    return True
def mand_c(c, n=300):
    z = 0
    for _ in range(n):
        z = z * z + c
        if abs(z) > 1e3: return False
    return True
random.seed(3); agree = 0; tot = 0
for _ in range(3000):
    c = tuple(random.uniform(-1.2, 1.2) for _ in range(3))
    a, b = bounded(c), mand_c(mass(c)) and mand_c(plane(c))
    tot += 1; agree += a == b
assert agree / tot > 0.995      # disagreements only right on the fractal boundary
ok(f"z → z² + c on triples is bounded iff mass(c) and plane(c) both are ({agree}/{tot} agree)")

# 4. random piles of n units usually cancel completely (triangle + even)
def can_vanish(t):
    p, q, r = t
    return p <= q + r and q <= p + r and r <= p + q and (p + q + r) % 2 == 0
for n in (10, 100, 1000):
    hits = 0
    for _ in range(4000):
        t = [0, 0, 0]
        for _ in range(n): t[random.randrange(3)] += 1
        hits += can_vanish(t)
    print(f"        n = {n:4d} even: random unit pile can vanish {hits/4000:.3f} of the time")
assert hits / 4000 > 0.99
ok("a random even-size pile of units cancels to 0 with probability → 1")

# 5. three-phase power: symmetrical components = mass and plane
ia, ib, ic = 10.0, 7.0, 4.0           # in-phase magnitudes on the three phases
neutral = abs(ia + ib * w * w + ic * w)  # phases at 0°, −120°, +120° ... any orientation works
assert abs(neutral - math.sqrt(ia*ia + ib*ib + ic*ic - ia*ib - ib*ic - ic*ia)) < 1e-12
ok("neutral current of a 3-phase load = √(a²+b²+c²−ab−bc−ca) = the plane norm")

# 6. rgb: removing gray is three-way cancellation; chroma = max − min
for _ in range(1000):
    r, g, b = (random.randint(0, 255) for _ in range(3))
    big, mid, small = sorted((r, g, b), reverse=True)
    assert big - small == max(r, g, b) - min(r, g, b)    # hsv chroma
    # the plane point of the color doesn't change when you add gray
    assert abs((r + g * w + b * w * w) - ((r + 9) + (g + 9) * w + (b + 9) * w * w)) < 1e-9
ok("rgb modulo gray is the plane (the hsv/hsl hue hexagon is its picture)")
print("\nall good.")
