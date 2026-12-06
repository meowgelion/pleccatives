# hyperfields, tracts, tropical

lean: [`hyperfields.lean`](../../tests/lean/pleccative/hyperfields.lean), [`tropical.lean`](../../tests/lean/pleccative/tropical.lean), [`kim.lean`](../../tests/lean/pleccative/kim.lean), [`sign_hypergroup.lean`](../../tests/lean/pleccative/sign_hypergroup.lean) · checks: `python/check_hyperfields.py`

this page is about where pleccatives sit next to existing math that has multivalued addition.

## sizes live in viro's triangle hyperfield

viro's triangle hyperfield is the nonnegative reals where `a ⊞ b` is every `c` that can be the third side of a triangle with sides `a, b`.

if you forget signs, pleccative addition lands inside it: `|x + y|` is always `|x| + |y|` or `||x| − |y||`, both valid third sides (`size_in_triangle`). sizes also multiply exactly (`size_mul`). so "size" is a morphism from the arms to the triangle hyperfield.

and the triangle shows up again for whole piles. a pile cancels to nothing exactly when its three totals form a triangle ([hyperaddition](../hyperaddition/hyperaddition.md)). for three numbers on three different rays, that's literally viro's "0 ∈ a ⊞ b ⊞ c".

## baker–bowler tracts: what fails, exactly

baker and bowler's *tracts* are the framework that unifies matroids, oriented matroids, valuated matroids and so on. a tract is a group `G` plus a "null set" `N` of formal sums that "add to zero", subject to:

- (T0) 0 ∈ N
- (T1) 1 ∉ N
- (T2) there's a **unique** ε with `1 + ε ∈ N`
- (T3) N is closed under multiplying by G

pleccative version: take `G` = signs × positive sizes (cyclic product), and let `N` = piles that can cancel to nothing (= triangles). then:

- T0, T1, T3 all hold. N is even closed under adding piles (`null_add`, `null_rotate`, `null_scale`), which is more than tracts ask for.
- **T2 fails.** both `−1` and `|1` cancel `+1` (`two_epsilons`). on top of that, tracts force `ε² = 1`, and in the cyclic sign group nothing but `+` squares to `+` (`no_square_root_of_one`).

so pleccatives are a natural example of "everything a tract wants except a unique negative". matroids over tracts lean on ε for the signs in the plücker relations, so you can't just plug pleccatives in. what a pleccative matroid should be is an open question. the obvious guess is to drop the signs like in characteristic 2 and require the three plücker products to form a triangle.

## the sign shadow vs kim's sign layer

see [the_plane_and_sign_shadow](../algebra/the_plane_and_sign_shadow.md) for ours. our 4-element sign shadow is an associative hypergroup that is **not** canonical, because `+` has two negatives.

kim's three-sign hypernumbers (arXiv:2602.21207) make a different choice, and the comparison is useful:

| | kim's Λ | our `|` |
|---|---|---|
| `Λa ⊞ (±b)` / `|a + (±b)` | `Λ(a + b)`, Λ absorbs | bigger wins by the difference |
| negative of the third sign | itself (`−Λa = Λa`) | doesn't exist (two cancellers instead) |
| symmetry | swap `+` and `−` only | all 6 permutations of the three signs |
| multivalued when | `Λ ⊞ Λ` | never, unless you use hyperaddition |
| sign layer | canonical hypergroup | associative, not canonical |
| associator gap for `+a, −b, Λc` | `2·min(a, b)` | `2·min(a, b, c, a + c − b)` |

the kim column's associator numbers are checked in `kim_brackets` (on a model of the single-valued part of their addition). our gap, measured along the tripod, is `associator_defect`. ours is zero exactly when `b ≥ a + c`, which is the associator theorem again. kim's never is.

the honest summary: kim's third sign records cancellation, and ours *is* a direction. they're different systems that both happen to embed the real line.

## the arms is the tropical line

take ℤ³ (or ℝ³) modulo `(1,1,1)`, i.e. piles modulo three-way cancellation. tropical geometers call this the tropical projective plane, and it's the same thing as our Plane. the **tropical line** in it is the set of points where the smallest coordinate shows up at least twice.

normalize the minimum to 0 and that's a point with two zeros and one `k ≥ 0`, i.e. `k·e₊`, `k·e|` or `k·e₋`. so **the tropical line is exactly the arms** (`tline_iff`): three rays from a common point.

with the hilbert (tropical) distance, a pile with sorted totals `L ≥ M ≥ S` is at distance exactly `M − S` from the arms, and Balance is one of the nearest points (`hilbert_to_arms`). so Balance has a tropical-geometry meaning: it's a nearest-point projection of the pile onto the tropical line.

## tropical pleccatives (an associative one)

"dequantize" the arms the way you get tropical math from ordinary math: rescale sizes by `a ↦ a^(1/h)`, add, scale back, and let `h → 0`. different-sign addition `(a^(1/h) − b^(1/h))^h` tends to `max(a, b)` on the winner's ray. so in the limit, **the bigger size just wins**, and an exact tie is where things get multivalued.

there are two natural ways to fill in the tie between `s·a` and `t·a` (`s ≠ t`):

- **naive**: you get `s·a`, `t·a`, or anything smaller on rays `s` or `t`. this is **not associative** (the kernel finds a counterexample in `tropical.lean`).
- **tropical pleccatives**: you get `s·a`, `t·a`, or anything smaller **on any ray**. this one **is associative**. the kernel checks every triple with sizes ≤ 3 (`tropical_assoc_upto3`), and python checks sizes ≤ 7.

**proved for every real size** in [`tests/lean_mathlib/pleccative_real/tropical.lean`](../../tests/lean_mathlib/pleccative_real/tropical.lean) (`t_assoc`). in fact it gets a closed form for any list (`tsum_iff`): let `m` be the biggest size. if all the size-`m` inputs share a ray, the answer is just that number. otherwise it's those size-`m` numbers plus everything smaller than `m`. that description doesn't care about order, so brackets can't matter.

and here's the twist: **+1 cancels both −1 and |1** (`two_cancellers`), which is exactly what the arms wanted, and it's associative. the price is unique negatives. so it can't be a hyperfield, and by `turn_never_cancels` no pleccative hyperfield can have this addition (`not_a_hyperfield`). it's an associative, commutative hyperaddition where every nonzero number has exactly two cancellers.

this is the *tropical extension* of the sign shadow by the ordered group of sizes. it's the same construction as the signed tropical hyperfield, just with three signs. so there is an associative "pleccative addition", as long as you're tropical about it.

compendium model K is the other natural tie rule (a tie between different rays goes to the *third* ray). it's a full hyperfield, proved for every real size in `tests/lean_mathlib/`, along with the one axiom list that K, V and F₄ all satisfy. see [real_sizes_and_the_axiom_list](../algebra/real_sizes_and_the_axiom_list.md).
