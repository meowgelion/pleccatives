# n signs, and orders

lean: [`order_and_n_signs.lean`](../../tests/lean/pleccative/order_and_n_signs.lean), [`bit_widths.lean`](../../tests/lean/pleccative/bit_widths.lean) · checks: `python/n_signs.py`, `python/n_sign_encoding.py`, [`tests/gap/five_signs.g`](../../tests/gap/five_signs.g)

## more than three signs

glue `n` rays at one zero, with the same rule: same ray adds, different rays fight.

- **brackets matter in exactly the same situation**: three different rays, middle < outer sum. a fourth ray adds no new way to fail. (checked for n = 3, 4, 5.)
- **a pile vanishes iff the polygon inequality holds**: the biggest total is at most all the others combined (plus even total, on the integers). three signs gives the triangle inequality, n signs gives the polygon one. (checked for n = 3, 4, 5.)
- **the no-go theorem is the same**: `+1` has `n − 1` opposites.
- **multiplication.** distributive tables with + as 1 are "loops" (latin squares with a 1). the counts:

  | n | 2 | 3 | 4 | 5 |
  |---|---|---|---|---|
  | distributive multiplications with + as 1 | 1 | **1** | 4 | 56 |

  so three signs is the last case where the multiplication is forced. from 5 on, some choices aren't even associative. (gap's LOOPS package confirms these counts: up to isomorphism there are 2 loops of order 4 and 6 of order 5, and 5 of those 6 are non-associative.)

## five signs: the first time multiplication gets interesting

for 5 signs there are 56 distributive multiplications with + as 1. up to relabelling the signs they're 6 different structures. gap's LOOPS package works out each one (`tests/gap/five_signs.g`):

| # | labelled versions | symmetries | associative | commutative | powers well-defined | two-sided inverses |
|---|---|---|---|---|---|---|
| 1 | 8 | 3 | no | no | no | no |
| 2 | 8 | 3 | no | no | no | no |
| 3 | 2 | 12 | no | no | **yes** | yes |
| 4 | 8 | 3 | no | no | no | no |
| 5 | 24 | 1 | no | no | no | no |
| 6 | 6 | 4 | yes | yes | yes | yes (cyclic ℤ/5) |

two things stand out:

- **the only commutative one is the cyclic group.** so if you want 5-sign multiplication to be commutative and distribute (with a 1), you get associativity for free. that's a fact about loops of order 5, but it reads naturally as a pleccative statement.
- **#3 is non-associative but still has well-defined powers** (it's power-associative and flexible). so "5-sign exponents" can make sense even without associativity.

## why three signs fit computers so well

n rays fit a b-bit word with nothing wasted exactly when `n` divides `2ᵇ − 1`, which happens exactly when **the multiplicative order of 2 mod n divides b**. the key lemma is that `2ᵇ mod n` only depends on `b` modulo that order (`pow_mod_period`). proved cases (`bit_widths.lean`):

| signs | fits b bits iff | so for 8 / 16 / 32 / 64 / 128 | lean |
|---|---|---|---|
| 2 | never (`2ᵇ − 1` is odd) | never | `two_never_fits` |
| 3 | b even | always | `fits3` |
| 5 | 4 ∣ b | always | `fits5` |
| 7 | 3 ∣ b | never | `fits7` |
| 15 | 4 ∣ b | always | `fits15` |
| 17 | 8 ∣ b | always | `fits17` |

and the encoding generalizes word for word. with `M = (2ᵇ − 1)/n`, use blocks `1..M`, `M+1..2M`, …, one per sign. the same code-level addition works: same block, add the size; different blocks, the bigger code loses the smaller size; tie, 0. turning every sign one step is "add M, wrap around". `python/n_sign_encoding.py` checks every pair of 8-bit codes for 3, 5, 15 and 17 signs (M = 85, 51, 17, 15), plus random 16-bit pairs.

the two-sign line explains something you've seen before. ordinary signed numbers can't split evenly around one zero, so computers pick between two's complement (lopsided: −128..127) and sign-magnitude (two zeros). three signs don't have that problem.

## orders

there's **no strict order that adding respects** (`no_compatible_order`). `−1` and `|1` are different, so one is smaller, but adding `+1` to both gives `0` and `0`. so "pleccative numbers are bigger/smaller than" can only ever be:

- comparing sizes (ignores the ray)
- a cyclic dominance like the compendium's `|1 ≺ −1 ≺ +1 ≺ |1` (not transitive, so not an order)
- an order that adding doesn't respect
