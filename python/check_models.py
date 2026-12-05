"""
bigger searches backing docs/checks/compendium_models.md (lean does the proofs).
    python3 check_models.py          (~30 s)
"""
from itertools import product, combinations
from arms import *

ok = lambda m: print("  ok  ", m)
sig = "+-|"

# D: the reported |6 can't come out of +5, -4, |10
h = hypersum_int([plus(5), minus(4), plec(10)])
assert sorted(r for _, r in h) == [1, 3, 5, 7, 9] and plec(6) not in h
ok("model D: +5, −4, |10 can only become |1 |3 |5 |7 |9, never |6")

# K: tropical extension of F4, associative + reversible up to size 5
third = lambda s, t: [u for u in sig if u not in (s, t)][0]
def kadd(x, y):
    (s, a), (t, b) = x, y
    if a == 0: return {y}
    if b == 0: return {x}
    if a != b: return {x if a > b else y}
    if s != t: return {(third(s, t), a)}
    return {zero} | {(u, r) for u in sig for r in range(1, a)}
for k in range(1, 6):
    el = [zero] + [(s, r) for s in sig for r in range(1, k + 1)]
    for x, y, z in product(el, repeat=3):
        assert set().union(*(kadd(w, z) for w in kadd(x, y))) == set().union(*(kadd(x, w) for w in kadd(y, z)))
        assert (z in kadd(x, y)) == (y in kadd(x, z))
ok("model K: associative and reversible for all sizes ≤ 5")

# multivalued product: every completion of the two given entries
subsets = [frozenset(c) for k in (1, 2, 3) for c in combinations(sig, k)]
fixed = {("-", "|"): frozenset("+"), ("|", "-"): frozenset("+-")}
free = [(a, b) for a in sig for b in sig if (a, b) not in fixed]
def H(t, A, B): return frozenset().union(*(t[(a, b)] for a in A for b in B))
n = strict = strict_id = weak_id = ident = 0
for vals in product(subsets, repeat=len(free)):
    t = dict(fixed); t.update(zip(free, vals)); n += 1
    sa = wa = True
    for a, b, c in product(sig, repeat=3):
        l, r = H(t, t[(a, b)], {c}), H(t, {a}, t[(b, c)])
        sa &= l == r; wa &= bool(l & r)
        if not wa: break
    one = all(t[("+", s)] == {s} and t[(s, "+")] == {s} for s in sig)
    strict += sa and wa; ident += one; strict_id += one and sa and wa; weak_id += one and wa
assert (n, strict, ident, strict_id, weak_id) == (823543, 49, 49, 0, 16)
ok("multivalued product: 823 543 completions; 49 strictly associative, none with + as 1; with + as 1: 16 weakly associative")

# O: pleccations don't commute in general
def pl(x, b):
    if x == 0: return None
    s = 1 if x > 0 else -1
    return x - s * b if abs(x) > b else 0 if abs(x) == b else x + s * b
assert pl(pl(36, 19), 18) != pl(pl(36, 18), 19)
ok("model O: (36|19)|18 = 35 but (36|18)|19 = 37")
print("\nall good.")
