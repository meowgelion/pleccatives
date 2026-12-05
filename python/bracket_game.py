"""
The bracket game: you're handed some pleccative numbers and you get to choose
the order and the brackets. Which answers can you force?

Prints, for multisets of n numbers with sizes 1..3, how often the bracketings
reach the whole hypersum. (Bracketings are always inside it; see check_all.py.)
"""
import sys
from itertools import combinations_with_replacement as cwr
from arms import signs, brackets, hypersum_int, show

nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5
pts = [(s, r) for s in signs for r in range(1, 4)]
print(" n   multisets   bracketings = hypersum   biggest gap example")
for n in range(2, nmax + 1):
    tot = eq = 0
    worst = None
    for ms in cwr(pts, n):
        brk, hyp = brackets(list(ms)), hypersum_int(list(ms))
        tot += 1
        eq += brk == hyp
        if brk != hyp and (worst is None or len(hyp) - len(brk) > worst[0]):
            worst = (len(hyp) - len(brk), ms, hyp - brk)
    ex = ""
    if worst:
        ex = " ".join(map(show, worst[1])) + "  misses " + " ".join(sorted(map(show, worst[2])))
    print(f"{n:2d}   {tot:9d}   {eq:9d} ({eq/tot:5.1%})       {ex}")
