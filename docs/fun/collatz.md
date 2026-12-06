# can pleccatives prove collatz?

short answer: no. the long answer is more fun, though, and there's a genuinely new collatz-type map in here.

lean: [`collatz.lean`](../../tests/lean/pleccative/collatz.lean) · checks: `python/collatz.py`

## the obvious version is two copies of the old problem

collatz: if the size is even, halve it; if it's odd, do `3x + 1`. with pleccatives, "3x" keeps the ray and "+ 1" is pleccative addition of `+1`.

- on the `+` and `−` rays, this is **exactly ordinary collatz on the integers** (`line_coll`). the `−` side is the famous negative-numbers version.
- the `|` ray is an **exact copy of the `−` ray**. swapping `−` and `|` leaves `+1` alone, so it commutes with the whole map (`coll_swap`). against `+1`, a pleccative acts like a negative, so of course it follows the negative orbit.

so the cycles are the known ones, doubled up (kernel-checked, and found by search up to 100 000 on every ray):

```
+1 → +4 → +2                     the usual one
−1 → −2      −5 → −14 → −7 → −20 → −10      −17 → … (18 steps)
|1 → |2      |5 → |14 → |7 → |20 → |10      |17 → … (18 steps)
```

using `|1` or `−1` as the "+1" just relabels the rays, and you get the same three cycle shapes. nothing new is learned about collatz, because the pleccative version *contains* ordinary collatz as a piece. proving it would need everything the original needs and more.

there's also a structural reason to expect no help. the only thing pleccative addition preserves is parity ([why_addition_breaks](../basics/why_addition_breaks.md)), and collatz is entirely about how parity interacts with ×3. that interaction is exactly what the pleccative structure ignores.

## the new one: tripling turns the ray

make the odd step multiply by `|3` instead of `3`, so the ray rotates `+ → | → − → +` on every odd step, then add `+1`. now the size does `3m − 1` on two of the rays and `3m + 1` on the third, depending on where you are:

```
+1 → |2 → |1 → −2 → −1 → +4 → +2 → +1                          (7 steps)
+41 → |122 → |61 → −182 → −91 → +274 → +137 → |410 → … → +82 → +41   (31 steps)
```

both cycles are checked by the lean kernel. every start up to size **1 000 000** on every ray falls into one of those two, and nothing ran off past 10¹⁵ (`python3 collatz.py 1000000`, about a minute). this is a collatz-type map on "ℤ with a mod-3 phase". as far as i know nobody has catalogued it. **open:** are those the only two cycles? does every orbit end in one? the usual heuristic (on average each odd step is followed by about two halvings, so ×3/4) says orbits should shrink, same as regular collatz. and conway proved that general collatz-type problems can be undecidable, so "it's hard" is the expected answer.

### all the rotating variants are one map

rotating the other way (×(−3)), adding `|1` instead of `+1`, or adding `−1`: each of these is the same map with the signs relabelled, so they all have the same two cycles, relabelled.

- ×(−3) is the **mirror image** of ×|3. swapping | and − turns one into the other (`coll_r_mirror`).
- `+ |1` is a **rotation**. multiplying every sign by `|` turns `+1` into `|1` and commutes with ×|3 (`coll_r_rotate`).

the search agrees: every variant shows exactly a 7-cycle and a 31-cycle, relabelled.

## what pleccatives *can* do for collatz

be a playground. the rotating map, and variants like rotating backwards or adding `|1`, give a family of collatz-like problems with three interacting phases. `python/collatz.py` searches cycles for any variant you write into the `variants` table.
