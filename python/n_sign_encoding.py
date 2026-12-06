"""
the thirds encoding for any number of signs.   python3 n_sign_encoding.py

with n signs and b bits, if n divides 2^b − 1 (see tests/lean/pleccative/bit_widths.lean),
let M = (2^b − 1)/n and use blocks 1..M, M+1..2M, …: every code is a number and
the same code-level addition works: same block → add the other size; different
blocks → the bigger code loses the smaller size; tie → 0. tested here against a
plain reference for every pair of 8-bit codes, for 3, 5, 15 and 17 signs.
"""
import random

def reference(n, x, y):  # (ray, size) pairs, unbounded sizes
    (s, a), (t, b) = x, y
    if a == 0: return y
    if b == 0: return x
    if s == t: return (s, a + b)
    if a > b: return (s, a - b)
    if b > a: return (t, b - a)
    return (0, 0)

def make(bits, n):
    M = (2**bits - 1) // n
    assert M * n == 2**bits - 1
    ray = lambda c: 0 if c == 0 else (c - 1) // M
    size = lambda c: c - ray(c) * M
    dec = lambda c: (ray(c), size(c))
    enc = lambda x: 0 if x[1] == 0 else x[0] * M + x[1]
    def add(x, y):  # the code-level rule, exactly as for three signs
        rx, ry, sx, sy = ray(x), ray(y), size(x), size(y)
        if rx == ry:
            return x + sy if sx + sy <= M else None          # None = overflow
        if sx == sy: return 0
        return x - sy if sx > sy else y - sx
    rot = lambda c: 0 if c == 0 else (c + M if c <= (n - 1) * M else c - (n - 1) * M)
    return M, dec, enc, add, rot

for n in (3, 5, 15, 17):
    M, dec, enc, add, rot = make(8, n)
    checked = 0
    for x in range(256):
        assert enc(dec(x)) == x
        for y in range(256):
            want = reference(n, dec(x), dec(y))
            got = add(x, y)
            if want[1] > M: assert got is None
            else:
                assert got is not None and dec(got)[1] == want[1] and (want[1] == 0 or dec(got)[0] == want[0])
                # rotating every sign by one is a symmetry
                g2 = add(rot(x), rot(y))
                assert g2 == rot(got)
            checked += 1
    print(f"  ok   {n:2d} signs in 8 bits (M = {M:3d}): all {checked} pairs match the reference, rotation is a symmetry")

random.seed(4)
for n in (3, 5, 15, 17):
    M, dec, enc, add, rot = make(16, n)
    for _ in range(200_000):
        x, y = random.randrange(2**16), random.randrange(2**16)
        want = reference(n, dec(x), dec(y)); got = add(x, y)
        if want[1] <= M:
            assert dec(got)[1] == want[1] and (want[1] == 0 or dec(got)[0] == want[0])
    print(f"  ok   {n:2d} signs in 16 bits (M = {M}): 200k random pairs")
print("\nall good.")
