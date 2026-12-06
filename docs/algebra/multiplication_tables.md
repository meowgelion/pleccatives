# every way to multiply signs

lean: [`sign_tables.lean`](../../tests/lean/pleccative/sign_tables.lean) · checks: `python/variations.py`

a sign table says which sign you get from sign × sign. sizes always multiply normally. there are 3⁹ = 19 683 possible tables, and this page sorts all of them.

## the big three facts

**1. distributing over pleccative addition = every row and column is a shuffle.** a table satisfies `x(y + z) = xy + xz` and `(y + z)x = yx + zx` exactly when each row and each column of the table hits all three signs (`dist_iff_latin`). that makes it a *latin square*, and there are 12 of them.

why: if multiplying by `s` sent two different signs `t, u` to the same sign `v`, then `s·(t1 + u1) = s·0 = 0` but `s·t1 + s·u1 = v1 + v1 = v2`. and conversely, if every row is a shuffle, multiplying is "relabel the rays and stretch", and both of those respect addition.

**2. if + also acts as 1, the cyclic table is the only one** (`cyclic_unique`):

```
 ×  |  +   −   |
----+-----------
 +  |  +   −   |
 −  |  −   |   +
 |  |  |   +   −
```

so `(−)(−) = |` isn't a weird choice somebody made. it's forced the moment you want distributivity and a 1.

**3. the cyclic table makes | and − mirror twins.** swapping them everywhere is a symmetry of addition *and* multiplication, just like swapping `i ↔ −i` in the complex numbers. anything you can say about `|` has a mirror statement about `−`.

## so how do you make | and − genuinely different?

you have to give something up. counted over all tables (`counts`):

| what you keep | how many tables | do they break the mirror? |
|---|---|---|
| + acts as 1 | 81 | most |
| + acts as 1, associative | 11 | 8 of the 11 do |
| + acts as 1, distributive | **1** (cyclic) | no |
| distributive, no 1 | 11 | 8 of the 11 do |
| distributive (any) | 12 | 8 of the 12 do |

so the real choice is between these:

- **keep the 1, drop distributivity.** example: *absorbing* (`|` swallows everything, `(−)(−) = +`). it's **associative** and commutative, keeps ordinary multiplication exactly, and `|` behaves completely differently from `−`. the cost: `|1·(+1 + (−1)) = 0` but `|1·(+1) + |1·(−1) = |2`, and you can't divide by pleccatives.
- **keep distributivity, drop the 1.** example: the compendium's *alternative quasigroup* `x∘y = 2 − x − y (mod 3)`. it distributes, you can always divide, it's not associative, and it breaks the mirror.

a natural guess is that associative multiplication gets in the way of pleccative exponents and non-associativity makes them easier. that's close but not quite: absorbing is associative and breaks the mirror just fine. the real blocker is **having a 1 and distributing together**. the non-associative tables escape because they drop the 1, not because they're non-associative.

## the named ones

proved by `named_tables`:

| table | + acts as 1 | associative | commutative | can divide | distributive | \| and − twins |
|---|---|---|---|---|---|---|
| cyclic | yes | yes | yes | yes | yes | yes |
| absorbing | yes | yes | yes | no | no | no |
| steiner (same → same, different → the third) | no | no | yes | yes | yes | yes |
| quasigroup `2 − x − y` | no | no | yes | yes | yes | no |

steiner treats all three signs exactly alike, `+` included, so there's no "1" at all.

## powers of a sign

repeated multiplication from 1 (`powers`):

| table | powers of `|` | powers of `−` |
|---|---|---|
| cyclic | `+ | − + | − …` | `+ − | + − | …` (mirror) |
| absorbing | `+ | | | | …` | `+ − + − + …` (ordinary) |

this is what "pleccative and negative are identical in function" means in the cyclic world: their power sequences are mirror images. in the absorbing world they're nothing alike.
