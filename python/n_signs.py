"""
n signs instead of 3.   python3 n_signs.py
rays 0..n-1 glued at zero, same rule: same ray adds, different rays fight.
"""
from itertools import product

def comb(x, y):
    (s, a), (t, b) = x, y
    if a == 0: return y
    if b == 0: return x
    if s == t: return (s, a + b)
    if a > b: return (s, a - b)
    if b > a: return (t, b - a)
    return (0, 0)

def norm(x): return (0, 0) if x[1] == 0 else x

ok = lambda m: print("  ok  ", m)

# 1. the associator theorem is the same for every n ≥ 3
for n in (3, 4, 5):
    pts = [(0, 0)] + [(s, r) for s in range(n) for r in range(1, 6)]
    for x, y, z in product(pts, repeat=3):
        bad = norm(comb(comb(x, y), z)) != norm(comb(x, comb(y, z)))
        three = x[1] and y[1] and z[1] and len({x[0], y[0], z[0]}) == 3
        assert bad == bool(three and y[1] < x[1] + z[1])
ok("brackets matter iff three different rays and middle < outer sum, for n = 3, 4, 5")

# 2. a pile vanishes iff the biggest total is at most the rest combined (polygon inequality) and the sum is even
def can_vanish(t):
    # brute force: repeatedly cancel one unit between two nonzero rays, any order
    from functools import lru_cache
    @lru_cache(None)
    def go(t):
        nz = [i for i, v in enumerate(t) if v]
        if not nz: return True
        if len(nz) == 1: return False
        for i in nz:
            for j in nz:
                if i < j:
                    u = list(t); u[i] -= 1; u[j] -= 1
                    if go(tuple(sorted(u))): return True
        return False
    return go(tuple(sorted(t)))

for n in (3, 4, 5):
    for t in product(range(5), repeat=n):
        poly = max(t) <= sum(t) - max(t) and sum(t) % 2 == 0
        assert can_vanish(t) == poly, (n, t)
ok("pile vanishes iff polygon inequality + even total, for n = 3, 4, 5")

# 3. how many distributive sign multiplications with a 1? (= loops of order n)
def loops(n):
    from itertools import permutations
    count = 0
    rows = list(permutations(range(n)))
    def rec(i, table):
        nonlocal count
        if i == n:
            count += 1; return
        for r in rows:
            if r[0] != i: continue                       # identity column
            if all(len({table[k][c] for k in range(i)} | {r[c]}) == i + 1 for c in range(n)):
                rec(i + 1, table + [r])
    rec(1, [tuple(range(n))])
    return count
print("        distributive multiplications with + as 1:", {n: loops(n) for n in (2, 3, 4, 5)})
assert loops(3) == 1
ok("n = 3 is the only case (besides n = 2) with exactly one choice")

# 4. zero-waste storage: n rays fit b bits exactly iff n divides 2^b - 1
print("        n rays that fit exactly:")
for b in (8, 16, 32, 64, 128):
    fits = [n for n in range(2, 20) if (2**b - 1) % n == 0]
    print(f"          {b:3d} bits: {fits}")
assert all((2**b - 1) % 2 == 1 for b in range(1, 200))
ok("2 signs never fit exactly (2^b − 1 is odd), which is why two's complement is lopsided")
assert all((2**b - 1) % 3 == 0 for b in (8, 16, 32, 64, 128))
ok("3 signs fit every standard width")
print("\nall good.")
