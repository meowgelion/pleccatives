"""
Tiny reference implementation of the Arms, so you can poke at things.

A number is a pair (sign, size) with sign in "+-|" and size >= 0.
Zero is (None, 0). Sizes can be ints or Fractions, both work.

    >>> show(comb(P(5), Q(7)))
    '|2'
"""
from fractions import Fraction as fraction
from functools import lru_cache
from itertools import combinations

signs = "+-|"
zero = (None, 0)


def mk(s, r):
    return zero if r == 0 else (s, r)


def plus(r): return mk("+", r)
def minus(r): return mk("-", r)
def plec(r): return mk("|", r)


def show(x):
    return "0" if x[1] == 0 else f"{x[0]}{x[1]}"


def comb(x, y):
    """the Arms combination ⊙"""
    (s, a), (t, b) = x, y
    if a == 0:
        return y
    if b == 0:
        return x
    if s == t:
        return (s, a + b)
    if a > b:
        return (s, a - b)
    if b > a:
        return (t, b - a)
    return zero


def totals(xs):
    t = {s: 0 for s in signs}
    for s, r in xs:
        if r:
            t[s] += r
    return t


def ranked(t):
    """signs sorted biggest total first (ties broken by the order + - |)"""
    return sorted(signs, key=lambda s: -t[s])


# ---------------------------------------------------------------- hyperaddition

def tri(a, b, c):
    return a <= b + c and b <= a + c and c <= a + b


def in_hypersum(t, x, integer=True):
    """is x in the hypersum of the totals t? (the triangle test)"""
    s, r = x
    if r == 0:
        sides = [t[u] for u in signs]
    else:
        if r > t[s]:
            return False
        sides = [t[u] - (r if u == s else 0) for u in signs]
    if not tri(*sides):
        return False
    return (sum(sides) % 2 == 0) if integer else True


def hypersum_int(xs):
    """all integer points the pile can annihilate down to"""
    t = totals(xs)
    out = {zero} if in_hypersum(t, zero) else set()
    for s in signs:
        for r in range(1, t[s] + 1):
            if in_hypersum(t, (s, r)):
                out.add((s, r))
    return out


def hypersum_brute(xs):
    """same thing by literally trying every annihilation schedule"""
    t = totals(xs)
    p, n, q = t["+"], t["-"], t["|"]
    out = set()
    for u in range(min(p, n) + 1):           # + against -
        for v in range(min(p - u, q) + 1):   # + against |
            for w in range(min(n - u, q - v) + 1):  # - against |
                rem = (p - u - v, n - u - w, q - v - w)
                live = [i for i in range(3) if rem[i] > 0]
                if len(live) <= 1:
                    out.add(zero if not live else (signs[live[0]], rem[live[0]]))
    return out


def balance(xs):
    t = totals(xs)
    l, m, s = ranked(t)
    return mk(l, t[l] - t[m])


def tug(xs):
    t = totals(xs)
    l, m, s = ranked(t)
    return mk(l, max(0, t[l] - t[m] - t[s]))


def tdist(x, y):
    """distance in the tripod (a tree): same ray -> difference, else walk through 0"""
    (s, a), (t, b) = x, y
    if a == 0 or b == 0 or s == t:
        return abs(a - b)
    return a + b


# ---------------------------------------------------------------- bracketings

def brackets(xs):
    """every value you can get by bracketing and reordering the list with ⊙"""
    key = tuple(sorted(xs, key=lambda p: (str(p[0]), p[1])))
    return _br(key)


@lru_cache(None)
def _br(xs):
    if len(xs) == 1:
        return frozenset([xs[0]])
    out = set()
    rest = range(1, len(xs))
    for k in range(len(xs) - 1):
        for c in combinations(rest, k):
            a_big = (xs[0],) + tuple(xs[i] for i in c)
            b_big = tuple(xs[i] for i in rest if i not in c)
            for a in _br(a_big):
                for b in _br(b_big):
                    out.add(comb(a, b))
    return frozenset(out)


# ---------------------------------------------------------------- multiplication

exp_of = {"+": 0, "|": 1, "-": 2}
from_exp = {0: "+", 1: "|", 2: "-"}


def mul(x, y):
    """cyclic multiplication: + is 0, | is 1, - is 2 in Z/3"""
    (s, a), (t, b) = x, y
    if a == 0 or b == 0:
        return zero
    return (from_exp[(exp_of[s] + exp_of[t]) % 3], a * b)


if __name__ == "__main__":
    import doctest
    doctest.testmod(verbose=False)
    print(show(comb(comb(plus(1), minus(1)), plec(1))), show(comb(plus(1), comb(minus(1), plec(1)))))
