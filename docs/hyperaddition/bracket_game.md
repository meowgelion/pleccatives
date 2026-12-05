# the bracket game

Someone hands you a list of pleccative numbers. You get to choose the order and the brackets. Which answers can you force?

Everything you can get is inside the hypersum ([hyperaddition](../hyperaddition/hyperaddition.md)), and if you're also allowed to split numbers into units you can get all of it. Without splitting it's more interesting. The compendium lists "attainable outcomes over bracketings" as an open problem (the Q028–Q042 block). Here's what's known.

## three numbers on three rays: solved

Sizes `a ≤ b ≤ c` on three different rays `α, β, γ` (any assignment). Up to commutativity there are only three bracketings:

- `(a + b) + c = γ·(c − b + a)`
- `(a + c) + b` and `(b + c) + a`:
  - if `c ≥ a + b`: both give `γ·(c − a − b)`
  - if `c < a + b`: they give `β·(a + b − c)` and `α·(a + b − c)`

So you get 2 or 3 answers. They're always the *edges* of the hypersum ball: the far edge on the big ray, plus either the near edge (one sign dominates) or the two tips on the small rays (triangle case). The center (Balance) is never a bracketing answer when all three sizes are positive.

Example: with `a = 4, b = 4, c = 5` (the list `|5, 4, −4`) you get `|5`, `+3`, `−3`.

(Checked for all sizes up to 8 in `check_all.py`. The derivation is short enough to do by hand. Not in Lean yet.)

## some obstructions

**gcd.** Every bracketing answer is a multiple of the gcd of the sizes, since `a + b` and `|a − b|` both are. The hypersum doesn't care about that. `+3, −3, |3` has hypersum `{±1, |1, ±3, |3}`, but bracketing only reaches the `3`s.

**Not just gcd.** `+2, −2, |2` has 0 in its hypersum (2-2-2 is a triangle), but every bracketing cancels two of them and leaves the third, so you never get 0. Same story for `+3, −4, |4` missing `|1, ±1`.

## how often do you get everything anyway?

Run `python3 bracket_game.py 6`. For lists of `n` numbers with sizes 1–3:

```
 n   multisets   bracketings = hypersum
 2          45          45 (100.0%)
 3         165         157 (95.2%)
 4         495         468 (94.5%)
 5        1287        1230 (95.6%)
 6        3003        2905 (96.7%)
```

Most of the time, bracketings already fill the hypersum. Misses happen with chunky, equal-ish pieces, where you don't have enough small change to land in between.

## open

- An exact description of the bracketing set for `n ≥ 4`, in terms of the sizes.
- Does the fraction above go to 1 as `n` grows (for bounded sizes)? It looks like it, but I haven't proved it.
- Which hypersum points need splitting? Something like "you need a piece of size ≤ d to hit points at distance d from the edge" feels right but I haven't nailed it down.
