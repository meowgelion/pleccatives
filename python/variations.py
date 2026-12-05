"""
every way to multiply signs, classified.   python3 variations.py

a "sign table" says what sign you get from sign × sign; sizes always multiply
normally. there are 3^9 = 19683 tables. for each we check: does + act as 1,
associative, commutative, can you divide (every row and column a permutation),
does it distribute over pleccative addition, and are | and − mirror twins.
"""
from itertools import product
from arms import comb, zero

s3 = "+-|"
pts = [zero] + [(s, r) for s in s3 for r in range(1, 4)]
swap = {"+": "+", "-": "|", "|": "-"}


def props(t):
    mul = lambda x, y: zero if x[1] == 0 or y[1] == 0 else (t[(x[0], y[0])], x[1] * y[1])
    rows = all(len({t[(a, b)] for b in s3}) == 3 for a in s3)
    cols = all(len({t[(a, b)] for a in s3}) == 3 for b in s3)
    return {
        "identity +": all(t[("+", s)] == s and t[(s, "+")] == s for s in s3),
        "associative": all(t[(t[(a, b)], c)] == t[(a, t[(b, c)])] for a, b, c in product(s3, repeat=3)),
        "commutative": all(t[(a, b)] == t[(b, a)] for a, b in product(s3, repeat=2)),
        "division": rows and cols,
        "distributive": all(mul(x, comb(y, z)) == comb(mul(x, y), mul(x, z)) and
                            mul(comb(y, z), x) == comb(mul(y, x), mul(z, x))
                            for x, y, z in product(pts, repeat=3)),
        "plec/minus twins": all(swap[t[(a, b)]] == t[(swap[a], swap[b])] for a, b in product(s3, repeat=2)),
    }


def table(rows):  # rows given as strings for + - | rows, columns + - |
    return {(a, b): rows[i][j] for i, a in enumerate(s3) for j, b in enumerate(s3)}


named = {
    "cyclic": table(["+-|", "-|+", "|+-"]),
    "absorbing": table(["+-|", "-+|", "|||"]),
    "steiner": table(["+|-", "|-+", "-+|"]),
    "quasigroup 2−x−y": table(["|-+", "-+|", "+|-"]),
}

if __name__ == "__main__":
    allp = [props(dict(zip(product(s3, s3), v))) for v in product(s3, repeat=9)]
    def count(**want):
        return sum(all(p[k.replace("_", " ").replace("twins", "plec/minus twins")] == v for k, v in want.items()) for p in allp)
    print(f"all tables: {len(allp)}")
    print(f"distributive: {sum(p['distributive'] for p in allp)} "
          f"(= division: {sum(p['distributive'] == p['division'] for p in allp) == len(allp)}, these are the 12 latin squares)")
    idn = [p for p in allp if p["identity +"]]
    print(f"+ acts as 1: {len(idn)}, associative: {sum(p['associative'] for p in idn)}, "
          f"distributive: {sum(p['distributive'] for p in idn)}")
    print(f"  associative with + as 1 but | and − NOT twins: {sum(p['associative'] and not p['plec/minus twins'] for p in idn)}")
    lat = [p for p in allp if p["distributive"]]
    print(f"distributive: associative {sum(p['associative'] for p in lat)}, twins {sum(p['plec/minus twins'] for p in lat)}, "
          f"commutative {sum(p['commutative'] for p in lat)}")
    print()
    cols = list(next(iter(allp)).keys())
    print("| table | " + " | ".join(cols) + " |")
    print("|---|" + "---|" * len(cols))
    for name, t in named.items():
        p = props(t)
        print(f"| {name} | " + " | ".join("yes" if p[c] else "no" for c in cols) + " |")
    print()
    for name, t in named.items():
        pw = {}
        for s in s3:
            seq, x = [], s
            for _ in range(6):
                seq.append(x); x = t[(x, s)]
            pw[s] = " ".join(seq)
        print(f"{name:28s} powers  |: {pw['|']:12s}  −: {pw['-']}")
