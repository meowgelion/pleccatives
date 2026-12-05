# n signs, and orders

lean: [`order_and_n_signs.lean`](../../lean/pleccative/order_and_n_signs.lean) · checks: `python/n_signs.py`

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

## why three signs fit computers so well

n rays fit a b-bit word with nothing wasted exactly when `n` divides `2ᵇ − 1`:

| signs | fits 8 / 16 / 32 / 64 / 128 bits? |
|---|---|
| 2 | **never** (`2ᵇ − 1` is odd, `two_never_fits`) |
| 3 | always (`thirds_fit`) |
| 5 | always (`five_fits`: 16ᵏ − 1) |
| 15, 17 | always (`seventeen_fits`: 256ᵏ − 1) |
| 7 | never for these widths |

the general rule: n signs fit b bits exactly when the multiplicative order of 2 mod n divides b (checked with pari/gp, see [gap_and_pari](../checks/gap_and_pari.md)).

the two-sign line explains something you've seen before. ordinary signed numbers can't split evenly around one zero in b bits, so computers pick between two's complement (lopsided: −128..127) and sign-magnitude (two zeros). three signs don't have that problem.

## orders

there's **no strict order that adding respects** (`no_compatible_order`). `−1` and `|1` are different, so one is smaller, but adding `+1` to both gives `0` and `0`. so "pleccative numbers are bigger/smaller than" can only ever be:

- comparing sizes (ignores the ray)
- a cyclic dominance like the compendium's `|1 ≺ −1 ≺ +1 ≺ |1` (not transitive, so not an order)
- an order that adding doesn't respect
