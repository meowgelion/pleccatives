"""
Cross-check the C library (c/plec.h) against the Python reference (arms.py).
Two implementations written separately, so a shared misunderstanding is less likely.

    cd c && cc -O2 -shared -fPIC -o libplecshim.so pyshim.c
    cd ../scripts && python3 check_c_vs_python.py
"""
import ctypes, os, random
from arms import comb, mul, zero, show

lib = ctypes.CDLL(os.path.join(os.path.dirname(__file__), "..", "c", "libplecshim.so"))
rays = ["+", "|", "-"]                       # block order in the encoding
c_types = {8: ctypes.c_uint8, 16: ctypes.c_uint16, 32: ctypes.c_uint32, 64: ctypes.c_uint64}


def decode(c, cap):
    if c == 0:
        return zero
    k = (c - 1) // cap
    return (rays[k], c - k * cap)


def encode(x, cap):
    s, r = x
    return 0 if r == 0 else rays.index(s) * cap + r


random.seed(7)
total = 0
for bits, ctype in c_types.items():
    cap = (2**bits - 1) // 3
    for name in ("add", "mul", "rot", "sub"):
        f = getattr(lib, f"shim_{name}{bits}")
        f.restype = ctypes.c_int if name == "sub" else ctype
    for _ in range(100_000):
        # small sizes so the math stays in range; random rays
        lim = min(cap, 10**6)
        x = (random.choice(rays), random.randint(0, lim))
        y = (random.choice(rays), random.randint(0, lim))
        x = zero if x[1] == 0 else x
        y = zero if y[1] == 0 else y
        cx, cy = encode(x, cap), encode(y, cap)
        want = comb(x, y)
        if want[1] <= cap:                    # otherwise C saturates (and flags it)
            assert decode(getattr(lib, f"shim_add{bits}")(ctype(cx), ctype(cy)), cap) == want, (bits, x, y)
        p = mul(x, y)
        if p[1] <= cap:
            assert decode(getattr(lib, f"shim_mul{bits}")(ctype(cx), ctype(cy)), cap) == p, (bits, x, y)
        assert decode(getattr(lib, f"shim_rot{bits}")(ctype(cx)), cap) == mul(("|", 1), x)
        total += 1
        a, b = ctype(), ctype()
        n = getattr(lib, f"shim_sub{bits}")(ctype(cx), ctype(cy), ctypes.byref(a), ctypes.byref(b))
        answers = {decode(a.value, cap)} | ({decode(b.value, cap)} if n == 2 else set())
        if x[1] and y[1] and x[0] != y[0] and x[1] + y[1] > cap:
            continue                        # answer doesn't fit; C saturates and flags
        for z in answers:
            assert comb(y, z) == x, (bits, x, y, z)
    print(f"  ok   {bits}-bit: C matches the Python reference on 100k random pairs")
print(f"{total} pairs, all good")
