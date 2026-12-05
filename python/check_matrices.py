"""
checks for docs/algebra/matrices.md  (needs mpmath)
    python3 check_matrices.py
"""
from mpmath import mp, mpf, mpc, exp, log, cos, sqrt, pi, factorial, matrix, expm, nstr

mp.dps = 40
ok = lambda m: print("  ok  ", m)

p = matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])        # sends + -> | -> - -> +
i3 = matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
assert p ** 3 == i3
ok("p³ = i")

t = log(2)
coef = [sum(t**k / factorial(k) for k in range(j, 90, 3)) for j in range(3)]
closed = [(exp(t) + 2 * exp(-t / 2) * cos(sqrt(3) * t / 2 - 2 * pi * j / 3)) / 3 for j in range(3)]
assert all(abs(a - b) < mpf(10) ** -35 for a, b in zip(coef, closed))
ok("series and closed form agree: " + ", ".join(nstr(c, 6) for c in coef))
assert [round(float(c), 5) for c in coef] == [1.05566, 0.70278, 0.24156]
ok("matches 1.05566 i + 0.70278 p + 0.24156 p² from the claim")

m = expm(t * p)
want = coef[0] * i3 + coef[1] * p + coef[2] * p ** 2
assert max(abs(m[r, c] - want[r, c]) for r in range(3) for c in range(3)) < mpf(10) ** -30
ok("matches the actual matrix exponential exp(ln2 · p)")

a, b, c = coef
w = exp(2j * pi / 3)
assert abs(a + b + c - 2) < mpf(10) ** -35
assert abs((a + b * w + c * w**2) - exp(w * t)) < mpf(10) ** -35
ok("mass a+b+c = 2 and plane image a + bω + cω² = 2^ω exactly")
assert abs(a**3 + b**3 + c**3 - 3 * a * b * c - 1) < mpf(10) ** -35
ok("det = a³+b³+c³−3abc = 1  (det exp(tp) = e^(t·trace p) = 1)")

# exponent law holds for pile addition (commuting matrices), here 2^(|1) · 2^(|1) = 2^(−1)·... check 2^(2p)
m2 = expm(2 * t * p)
assert max(abs(m2[r, c] - (m * m)[r, c]) for r in range(3) for c in range(3)) < mpf(10) ** -30
ok("2^(|1) · 2^(|1) = 2^(|2): exponent laws hold for matrix (pile) addition")

# but the matrix of |1 + (−1) is p + p², not the zero matrix the arms would give
assert (p + p**2) != matrix(3, 3)
ok("matrix addition is pile addition: |1 + (−1) is p + p², not 0")
m_neg = expm(t * p**2)          # 2^(−1) where −1 = p² (cyclic product)
want_neg = coef[0] * i3 + coef[2] * p + coef[1] * p ** 2
assert max(abs(m_neg[r, c] - want_neg[r, c]) for r in range(3) for c in range(3)) < mpf(10) ** -30
ok("2^(−1) = 1.05566 i + 0.24156 p + 0.70278 p²: the mirror of 2^(|1), and not 1/2")
k = 2 * pi / (3 * sqrt(3))
e = expm(k * (p - p**2))
assert max(abs(e[r, c] - p[r, c]) for r in range(3) for c in range(3)) < mpf(10) ** -30
ok("|1 = exp((2π/3√3)(p − p²)), the pleccative version of i = e^(iπ/2)")
full = expm((2 * pi / sqrt(3)) * (p - p**2))
assert max(abs(full[r, c] - i3[r, c]) for r in range(3) for c in range(3)) < mpf(10) ** -30
ok("exp((2π/√3)(p − p²)) = i, so logs are defined up to multiples of that")
print("\nall good.")
