# subtraction and multiplication

lean: [`questions.lean`](../../tests/lean/pleccative/questions.lean), [`symmetry.lean`](../../tests/lean/pleccative/symmetry.lean)

## A) subtraction

The question: does `|2 − |1` come out as `|1` or `|3`? And since `−|1` isn't allowed, what is `|1 − |2`?

I think the right definition is the one ordinary subtraction already satisfies: **`x − y` is whatever you add to `y` to get `x`.** So "add it back" always works: `y + (x − y) = x`. The question is just how many answers there are.

Working it out case by case (`y` nonzero, `y = t·b`):

| situation | `x − y` | example |
|---|---|---|
| `x` on a *different* ray from `y` | one answer: `x`'s ray, size `size(x) + b` | `+3 − |2 = +5` |
| `x` on the same ray, at least as big | one answer: `t·(size(x) − b)` | `|2 − |1 = |1` |
| `x` on the same ray but smaller, or `x = 0` | **two** answers, one on each of the other rays, size `b − size(x)` | `|1 − |2 = ±1` |

The first row is the contrarian thing again. Against a positive, `|2` acts like `−2`, so taking it away adds 2.

That settles the two questions:

- **`|2 − |1 = |1`**, and it's the only answer (`plec2_sub_plec1`). `|3` fails the add-back test: `|1 + |3 = |4`, not `|2`.
- **`|1 − |2 = ±1`**: `+1` and `−1` both work and nothing else does (`plec1_sub_plec2`).

So `±` is exactly the right symbol for it. You can't pick just one of the two, either:

**Theorem** (`no_fair_subtraction`). No single-valued subtraction can both always give a valid answer and treat `+` and `−` the same way (i.e. commute with swapping them).

The reason is that swapping `+` and `−` is a symmetry of the whole system that fixes `|1` and `|2`. A fair rule would have to give an answer that's also fixed by the swap, but the swap turns `+1` into `−1` and vice versa.

Note this also hits ordinary numbers. `3 − 5` has two answers, `−2` and `|2` (check: `5 + |2 = 3`). If you want to keep normal subtraction for normal numbers, you can add a convention like "when undershooting between `+` and `−`, prefer the ordinary answer". But once you start from a pleccative there's nothing to prefer, and `±` is the honest answer.

If you'd rather define `x − y` as `x + (opposite of y)`, you run into the same wall from the other side: `|y` has two opposites (`+y` and `−y`), so it's `±` again.

## C) multiplication

The question is whether to extend ordinary multiplication or make something new.

### what you can't have

**Theorem** (`no_group_with_minus`). Suppose the signs multiply associatively with `+` as the identity, and `|` has an inverse (so you can divide by pleccatives). Then `(−)(−) ≠ +`.

The proof is three tiny cases depending on what `(−)(|)` is. It's the same "three is odd, minus wants a partner" thing as in [why_addition_breaks](../basics/why_addition_breaks.md).

So it's one or the other: **divide**, or **keep `(−)(−) = +`**.

### option 1: cyclic (my pick)

Treat signs as rotations by thirds: `+` = 0, `|` = 1, `−` = 2, added mod 3, and multiply sizes as usual.

```
 ×  |  +   −   |
----+-----------
 +  |  +   −   |
 −  |  −   |   +
 |  |  |   +   −
```

- positive × positive is completely normal
- associative and commutative, `+1` is the identity, and you can always divide by anything nonzero (see [reciprocals_and_fractions](reciprocals_and_fractions.md))
- **it distributes over pleccative addition**: `x(y + z) = xy + xz` (`mul_comb`). That's free, because multiplying is just "relabel the rays, then stretch", and both of those are symmetries of the addition.
- the price: `(−)(−) = |`, so ordinary negative numbers don't multiply like negatives anymore. `(−3)(−4) = |12`.

This is also exactly how `1, ω, ω²` multiply in the complex plane (`unit_mul` in [`plane.lean`](../../tests/lean/pleccative/plane.lean)), which fits nicely with the Plane model.

### option 2: absorbing

Keep all ordinary multiplication and let `|` swallow everything: anything times a pleccative is pleccative.

- extends real multiplication exactly, associative and commutative
- the price: **distributivity breaks**: `|1 · (+1 + (−1)) = 0` but `|1·(+1) + |1·(−1) = |1 + |1 = |2` (`absorbing_not_distrib`). Division by pleccatives is ambiguous: `|6 ÷ |2` could be `+3`, `−3` or `|3`.

### the others in the compendium

Steiner (same → same, different → the third one) and the alternative quasigroup both give up the identity and associativity. The multivalued product isn't pinned down yet. I'd say cyclic is the clear winner if you care about algebra (distributive and divisible). Absorbing wins if you care most about not changing anything people already know.

### what to target, if you make a new operation

The properties that come for free with cyclic are associativity, commutativity, an identity, unique division, distributivity over pleccative addition, and the same size as ordinary multiplication. The one thing you give up is the ordinary sign rule for two negatives, and the theorem above says that's unavoidable if you want division.
