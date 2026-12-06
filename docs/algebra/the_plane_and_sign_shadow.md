# the Plane, and the sign shadow

lean: [`plane.lean`](../../tests/lean/pleccative/plane.lean), [`sign_hypergroup.lean`](../../tests/lean/pleccative/sign_hypergroup.lean)

## the Plane

Put the three rays in the complex plane at 120° apart: `+` at 1, `|` at ω, `−` at ω², where `ω = e^{2πi/3}`. Now add like vectors.

- it's associative (it's vector addition)
- but `+1 + (−1)` is no longer 0. You need all three: `1 + ω + ω² = 0`, so **`+1 + (−1) + |1 = 0`**
- the inverse of `+1` is "`−1` and `|1` together", the pile `(0, 1, 1)`

This is Tim Golden's polysign P3, and it's the complex numbers wearing a hat. It gives up two-way cancelling, which the no-go theorem says is the price of associativity.

**Piles → Plane.** Send a pile `(P, N, Q)` to `P + Nω² + Qω`. Two piles land on the same point exactly when they differ by the same amount on all three rays (`to_plane_eq_iff`). So the Plane is literally *piles, modulo three-way cancellation*. That's why Balance (which does the three-way cancel first) lines up with the Plane. The hypersum ball's radius is exactly the three-way cancellation that the Plane throws away.

**Integer points** are the Eisenstein integers `a + bω`. The norm `a² − ab + b²` is multiplicative (`norm_mul`, proved with Lean's `grind`), there are six units `±1, ±ω, ±ω²`, and the compendium's factorizations check out:

```
7  = (3 + ω)(3 + ω²)
13 = (4 + ω)(4 + ω²)
19 = (5 + 2ω)(5 + 2ω²)
3  = −ω²(1 − ω)²
```

The cyclic sign product from [subtraction_and_multiplication](../algebra/subtraction_and_multiplication.md) is exactly multiplication of `1, ω, ω²` (`unit_mul`).

## the sign shadow

Forget sizes and only keep the sign, or 0. "Adding" two signs gives the set of signs the answer could have:

```
0 ⧺ x = {x}
x ⧺ x = {x}
x ⧺ y = {x, y, 0}     (x ≠ y, both nonzero)
```

For example `+ ⧺ − = {+, −, 0}`, because `+a + (−b)` can come out any of those ways, but never `|`.

**This little four-element thing is associative** (`hadd_assoc`, checked over all 64 triples), commutative, has 0 as identity, and is reproductive (`x ⧺ everything = everything`). So it's an honest hypergroup in Marty's sense, even though the Arms itself isn't associative. And the Arms really does cast this shadow: the sign of `x + y` is always one of the signs in `sign(x) ⧺ sign(y)` (`shadow_comb`).

Restricted to `{0, +, −}`, it's the usual *sign hyperfield* from tropical geometry, where `1 + (−1) = {−1, 0, 1}`. So the shadow is just three copies of it glued at 0.

Cyclic multiplication distributes over it (`ymul_distrib`). What it **can't** be is a hyperfield. Hyperfields need every element to have exactly one negative, and `+` has two (`two_negatives`). That's the same obstruction yet again. Honestly it's kind of funny how every road leads back to "+1 has two opposites".
