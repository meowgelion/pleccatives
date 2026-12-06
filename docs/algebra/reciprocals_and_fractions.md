# reciprocals and fractions

lean: [`powers.lean`](../../tests/lean_mathlib/pleccative_real/powers.lean) (mathlib), [`symmetry.lean`](../../tests/lean/pleccative/symmetry.lean) · checks: `python/check_powers.py`, `tests/gap/powers.g`, `tests/pari/powers.gp`, `c/powers_check.c`

this uses the cyclic product: sizes multiply, signs add as thirds of a turn (`+` is 0, `|` is 1, `−` is 2). see [subtraction_and_multiplication](subtraction_and_multiplication.md) for why that's the product to use.

## reciprocals

the reciprocal of `s·a` is the inverse sign with the inverse size:

```
1/(+a) = +1/a        1/(|a) = −1/a        1/(−a) = |1/a
```

`+` is its own inverse, and `|` and `−` are each other's, because `| · −` is a full turn. so `1/|2 = −½` and `1/−2 = |½`. check: `|2 · −½ = +1`.

**theorem** (`mul_recip`, `recip_unique`). every nonzero number has exactly one reciprocal. also `1/(1/x) = x` (`recip_recip`) and `1/(xy) = (1/x)(1/y)` (`recip_mul`).

the reciprocal does not respect pleccative addition, the same way `1/(a + b) ≠ 1/a + 1/b` for ordinary numbers. `1/(+2 ⊙ |1) = +1`, but `1/(+2) ⊙ 1/(|1) = +½ ⊙ −1 = −½`.

this is all specific to the cyclic product. with the absorbing product (`|` swallows everything), **pleccatives have no reciprocals at all**: anything times `|n` is pleccative, so it's never `+1` (`absorbing_no_recip`). that's another way of saying the absorbing product can't divide.

## division

`x / y` is `x · (1/y)`, defined for every `y ≠ 0`, and it undoes multiplication: `(x/y)·y = x` (`dv_mul`). the sign rule is "first sign minus second sign" in thirds:

| ÷ | `+` | `|` | `−` |
|---|---|---|---|
| `+` | `+` | `−` | `|` |
| `|` | `|` | `+` | `−` |
| `−` | `−` | `|` | `+` |

so `|6 / |2 = +3` (same signs always give `+`), `|3 / −2 = −3/2`, and `+1 / |1 = −1`.

compare with ordinary numbers, where same signs also give `+`. the table is the multiplication table with the second sign mirrored.

## fractions

a pleccative fraction is `a/b` with `a` and `b` pleccative whole numbers, `b ≠ 0`. two things make them behave like school fractions.

**theorem** (`frac_eq`). `a/b = c/d` exactly when `ad = bc`.

so `|2/−4 = |1/−2 = +1/|2` (all three are `−½`), and every fraction can be written with a positive denominator: move the denominator's sign up by dividing. `a/(s·b) = (a/s)/b`. in that form a fraction is just a sign and an ordinary fraction: `|3/−2` is `−` times `3/2`.

**theorem** (`frac_add`). `a/b ⊙ c/d = (ad ⊙ bc)/(bd)`.

this is the cross-multiplying rule, with pleccative addition on top. it works because the cyclic product distributes over ⊙ (`mul_comb`), which is the one fact the proof uses. for example

```
|1/2 ⊙ −1/3 = (|1·3 ⊙ 2·−1)/6 = (|3 ⊙ −2)/6 = |1/6
```

and indeed `|½` beats `−⅓` by `⅙` on the `|` ray.

the associator theorem doesn't care whether sizes are whole numbers or fractions ([real_sizes_and_the_axiom_list](real_sizes_and_the_axiom_list.md)), so pleccative fractions have the same "brackets matter exactly when three rays and middle < outer sum" rule. clearing denominators turns any fraction problem into a whole-number one: multiply everything by the common denominator, which only stretches sizes, and stretching respects ⊙.

powers and roots, including negative and fractional exponents, are on [exponents_and_roots](exponents_and_roots.md).
