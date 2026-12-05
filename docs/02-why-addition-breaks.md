# why addition can't be fixed (and what survives)

Lean: [`NoGo.lean`](../lean/Pleccative/NoGo.lean), [`Parity.lean`](../lean/Pleccative/Parity.lean)

## the one-line obstruction

In any monoid (associative, with an identity), inverses are unique:

```
q = q·1 = q·(p·n) = (q·p)·n = 1·n = n
```

In the Arms, `+1` has two inverses: `−1` and `|1`. So:

**Theorem** (`no_assoc_addition`). There's no associative operation on the Arms with 0 as identity in which `+1` cancels both `−1` and `|1`.

The theorem doesn't even assume the operation agrees with the Arms anywhere else. Those two cancellations alone kill it. So any "fix" has to drop one of these:

- associativity → the Arms as it is
- two-way cancellation → the Plane ([06](06-the-plane.md))
- single-valued answers → hyperaddition ([03](03-hyperaddition.md))
- being a binary operation → combination / Balance ([03](03-hyperaddition.md#combination-the-single-valued-version))

## the minus sign doesn't fit

Here's a related fact, and I think it's the real reason three signs feel weird.

Say the signs multiply cyclically, so they form a group `{1, w, w²}` with `w³ = 1`. An honest minus sign `m` should square to 1. **Then m = 1** (`minus_collapses`).

- If `m = w`, then `w² = 1`, so `w = w³ = 1`. Contradiction.
- If `m = w²`, then `w⁴ = 1`, but `w⁴ = w`. Contradiction.

So among three cyclic signs, "minus" is forced to be the same as "plus". That's exactly what happens in F₄, the 4-element field, where `x + x = 0`. It's also the same parity reason behind the compendium's "a finite sign group has even size" theorem. There's a version of this for multiplication in [04](04-subtraction-and-multiplication.md).

## the associative shadow: one bit

Say you want a map `f` from the Arms into some associative world (any monoid `M`) that respects addition: `f(x + y) = f(x)·f(y)`. How much can f remember?

**Theorem** (`envelope`, integer sizes). `f(x)` only depends on whether `size(x)` is even or odd. On top of that, `f(+1) = f(−1) = f(|1)` and `f(+1)² = 1`.

And that bit really does survive. Parity of size respects addition (`mag_comb_parity`), because `a + b`, `a − b` and `b − a` all have the same parity. So the universal associative image of the integer Arms is ℤ/2.

The proof goes like this. The images commute, since `f(x)f(y) = f(x+y) = f(y+x) = f(y)f(x)`. The three units all multiply pairwise to 1, so by inverse-uniqueness they're all equal to some `g` with `g² = 1`. Then `f(s·n) = gⁿ`.

**Over the reals, the bit dies too.** `f(+r) = f(+r/2)² = 1`. So every such map on the real Arms is constant. That matches the compendium's "exponential maps are trivial" result, and the integer case is the one place a little information survives.

If sizes come from some other ordered group `A` (ℤ, ℝ, ℤ[½], ℤ², ...), the same argument gives `A/2A` as the associative shadow: ℤ/2 for ℤ, trivial for ℝ or ℚ or ℤ[½], (ℤ/2)² for ℤ². (That general version is a paper argument, not in Lean.)
