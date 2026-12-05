"""
pleccative collatz.   python3 collatz.py

x ↦ x/2 if the size is even, else 3x + 1, where "3x" keeps the ray (or rotates
it, in the cyclic variant) and "+ 1" is pleccative addition of some unit.
we look for every cycle reachable from sizes up to 10^5 on every ray.
"""
from arms import comb, mul, zero

def step_factory(unit, three):
    def step(x):
        s, r = x
        if r == 0: return zero
        if r % 2 == 0: return (s, r // 2)
        return comb(mul(three, x), unit)
    return step

def cycles(step, limit=100_000, cap=10**15):
    found, seen_global = set(), {}
    for s in "+-|":
        for r in range(1, limit + 1):
            x, path = (s, r), []
            local = {}
            while x not in local and x not in seen_global and x[1] < cap:
                local[x] = len(path); path.append(x); x = step(x)
            if x in local:
                cyc = path[local[x]:]
                k = min(range(len(cyc)), key=lambda i: (cyc[i][1], cyc[i][0]))
                found.add(tuple(cyc[k:] + cyc[:k]))
            for y in path: seen_global[y] = True
    return sorted(found, key=lambda c: (len(c), c))

def show(c):
    return " → ".join(("0" if x[1] == 0 else f"{x[0]}{x[1]}") for x in c)

variants = {
    "3x + (+1)": step_factory(("+", 1), ("+", 3)),
    "3x + |1": step_factory(("|", 1), ("+", 3)),
    "3x + (−1)": step_factory(("-", 1), ("+", 3)),
    "|3·x + (+1)  (rotate while tripling)": step_factory(("+", 1), ("|", 3)),
    "−3·x + (+1)  (rotate the other way)": step_factory(("+", 1), ("-", 3)),
    "|3·x + |1": step_factory(("|", 1), ("|", 3)),
    "|3·x + (−1)": step_factory(("-", 1), ("|", 3)),
}
if __name__ == "__main__":
    import sys
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000
    for name, st in variants.items():
        cs = cycles(st, limit)
        print(f"{name}: {len(cs)} cycles")
        for c in cs:
            print("    " + (show(c) if len(c) < 12 else show(c[:6]) + f" → … ({len(c)} steps)"))
