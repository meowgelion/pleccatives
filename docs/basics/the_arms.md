# the Arms

The Arms is the default model: three rays `+`, `−`, `|` that all share one zero. A number is a sign plus a size, written `s·a`. Here the addition is written `+`. The compendium and the Lean code write it as `⊙`.

- same sign: `s·a + s·b = s·(a+b)`
- different signs: the bigger size wins by the difference, and a tie gives 0

lean: [`basic.lean`](../../tests/lean/pleccative/basic.lean), [`normal.lean`](../../tests/lean/pleccative/normal.lean)

## stuff that just works

- **0 does nothing**: `0 + x = x`.
- **Commutative**: `x + y = y + x`. (`comb_comm`)
- **Every number has an opposite**, in fact two of them: `+1 + (−1) = 0` and `+1 + |1 = 0`. (`two_inverses`)
- **No cancelling**: `+1 + x = 0` has two solutions, so you can't "subtract +1 from both sides". (`not_cancellative`)
- **Every relabelling of the rays is a symmetry.** Swap `+` and `|`, or rotate all three, and the addition table doesn't change. That's 6 symmetries, the full S₃. (`map_comb` in [`symmetry.lean`](../../tests/lean/pleccative/symmetry.lean)) So `+` isn't special as far as addition is concerned. Only multiplication can single out a sign.
- **Scaling works**: multiplying every size by `k` respects addition. (`scale_comb`)

## any two rays are just the number line

Pick two rays, say `+` and `|`. Read `+a` as the integer `a` and `|a` as `−a`. On those two rays, the pleccative addition turns into ordinary integer addition, and the reading is one-to-one. (`line_comb`, `line_inj` in [`assoc.lean`](../../tests/lean/pleccative/assoc.lean))

So with two signs nothing new happens; you've got ℤ (or ℝ). Everything strange comes from having three.

That also means the Arms is *diassociative*: anything built from just two numbers never depends on brackets (`assoc_on_two`). Power-associativity, the flexible law, and the alternative laws all come for free.

## exactly when brackets matter

**Theorem** (`assoc_iff`). `(x + y) + z ≠ x + (y + z)` exactly when

1. x, y, z are nonzero and on three *different* rays, and
2. `size(y) < size(x) + size(z)`.

Here's why. In `(x + y) + z` the middle number y fights x first, and in `x + (y + z)` it fights z first. If y is big enough to beat both of them outright, it doesn't matter who goes first: either way you get y's ray with size `b − a − c`. If it isn't, then whoever y meets first eats part (or all) of it, and the leftover is different.

Example: `+1, −3, |1` has middle size 3 ≥ 1 + 1, so it's associative (both sides give `−1`). But `+1, −1, |1` (the compendium's example) has 1 < 2, so it isn't.

The Lean proof rewrites everything with one lemma (`comb_of`, which says what `+` does in terms of sign and size), splits the ifs, and lets `omega` finish. I also brute-force checked it on every triple with sizes 0 to 7 (`python/check_all.py`).

### how often?

Pick three signs uniformly at random and three sizes uniformly from [0, 1]:

- the chance all three signs are different is 3!/3³ = 6/27
- given that, the chance the middle size is less than the other two combined is 1 − 1/6 = 5/6 (the region `b ≥ a + c` in the unit cube has volume 1/6)

So brackets matter with probability **5/27 ≈ 0.185**. The simulation in `check_all.py` agrees.

(Side note from doing this: if you simulate it with floats you get about 0.30, because floating point addition isn't associative either. You end up measuring the computer instead of the pleccatives. The script uses exact fractions for that reason.)
