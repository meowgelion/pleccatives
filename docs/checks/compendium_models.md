# auditing the compendium's provisional models

lean: [`models/`](../../tests/lean/pleccative/models/) (one file per model, fixes in `model_fixes.lean` and `model_spiral.lean`) · gap: [`tests/gap/models.g`](../../tests/gap/models.g) · pari/gp: [`tests/pari/models.gp`](../../tests/pari/models.gp) · python: `python/check_models.py`, `python/check_spiral.py`

the compendium lists a dozen alternative or half-finished models. each one was formalized exactly as written, with unstated cases left as "unspecified" instead of guessed. then the stated claims were checked, contradictions searched for, and the question asked: can any way of filling the gaps rescue what fails?

"consistent" below means there's a concrete model in lean that satisfies the stated rules, so the rules can't contradict each other.

## summary

"before" is the model as the compendium writes it. "after" is with the fixes below.

| model | before | after | the main finding |
|---|---|---|---|
| **R** binary-tagged reals | ✅ | ✅ | all 4 counterexamples confirmed; no additive or multiplicative identity |
| **S** sign-reversing | ✅ where specified | ✅ | every failure uses only stated rules, so **no completion can fix them**. that's a property of S, not a bug |
| **O** real pleccation | ✅ | ✅ | all 7 examples confirmed; outputs keep x's sign; two pleccations don't commute |
| **H** hierarchical absorption | ⚠️ | ✅ associative / ❌ distributive (proved impossible) | addition is an ordered monoid. multiplication made **associative** by letting pleccatives win. **distributive is impossible** while ordinary numbers multiply normally |
| **D** charged fusion | ❌ | ✅ | the reported `|6` is impossible. with the whole pile as the state, D doesn't depend on order and loses nothing |
| **K** tripod hyperfield | ✅ | ✅ | a real hyperfield: the tropical version of F₄. proved for all real sizes ([real_sizes_and_the_axiom_list](../algebra/real_sizes_and_the_axiom_list.md)) |
| **V** six-sign valued | ✅ | ✅ | a real hyperfield with an honest −1 |
| **I** indeterminate pole | ⚠️ | ✅ | `i·r` = the uncertainty. report a pile as Balance + i·(smallest total). matches the stipulation exactly, order-free, and compatible with rotating and scaling |
| **multivalued product** | ⚠️ | ✅ three routes | weak associativity (16 tables, the best possible with + as 1), or drop + as 1 (strict, but degenerate), or set `H(|,−) = {+}` (= cyclic, strict) |
| **orderings** | ✅ | ✅ | the compendium's own warning, proved |
| **L** Lie-theoretic | — | — | still undefined; its one concrete claim holds, and the plane and the circulant matrices are working models |
| **spiral** | — | ✅ defined | three interleaved log-spirals, `s·a ↦ ω^j · a^(1+ik)`. the cyclic product is exact, and real-axis crossings respect multiplication. addition needs a choice (snapping isn't associative) |

## who checked what

every model is proved in lean, then redone from scratch in gap (finite tables, exhaustive) and pari/gp (real, complex and series arithmetic). the three were written separately, so a mistake would have to happen the same way three times.

| model | lean | gap (`tests/gap/models.g`) | pari/gp (`tests/pari/models.gp`) |
|---|---|---|---|
| R | the 4 counterexamples | the 4 counterexamples | still non-associative with √2 and π |
| S | `no_completion_*` | (S is covered by lean + python) | (same) |
| O | 7 examples, non-commuting | 7 examples, non-commuting | the jump at x = b with 40-digit offsets |
| H fix | `h_mul_assoc`, `h_no_distributive` | associative and commutative on 13 elements, the distributivity counterexample | associative with rational sizes, 2000 random triples |
| D fix | `six_impossible`, `d_order_free` | every reachable answer of (5, 4, 10) | same, recomputed |
| K | `kmem`, `associative_upto2`; all real sizes: `k_field` (mathlib) | associative, reversible, unique negatives (sizes ≤ 4); sign level = GF(4) via `Z(4)` | sign level = GF(4) via `ffgen` |
| V | `v6` hyperfield laws | all laws on 7 elements; sign group is C6 | signs of real laurent series: products multiply, sums land in the table, cancellation hits all 6 signs |
| I fix | `i_stipulation`, `i_two_signs`, `i_rotate`, `i_scale` | the same four, integer piles | the same with rational piles and scalings |
| multivalued | `route2`, `route3`, `cyclic_sets` | 49 → 0 strict / 16 weak, all 823 543 completions → 49 strict, the cyclic route | (finite, so gap's job) |
| spiral | `spiral_obstruction`, `angle_mul`, `no_collisions` | angle grid: angles add, no collisions | the actual complex points to 60 digits: product is exact, the twist is multiplicative, the axis crossings, |1·|1 ≠ |1 |

both scripts fail loudly if any line is wrong. i checked that by breaking one expected answer in each (D's list), and both stopped with `FAIL: D`.

## the fixes

### D: keep the pile

make D's state the three sign totals instead of (position, charge). then:

- **order can't matter**: `totals (xs ++ ys) = totals (ys ++ xs)` (`d_order_free`)
- **nothing is forgotten**: everything the list could cancel to is determined by the state, and lists with different totals stay different
- **the worked example, corrected**: `+5, −4, |10` has state (5, 4, 10). left to right gives `|9`, Balance gives `|5`, and the full set of answers is `|1, |3, |5, |7, |9`

the old "charge" can be read off the pile if you want it, but it no longer has to carry history.

### H: associative yes, distributive no

- **the fix**: anything times a pleccative is the pleccative of the product of sizes, and zero still absorbs. `−3 × |2 = |6`. this is associative and commutative (`h_mul_assoc`, `h_mul_comm`), keeps 1 as the identity, and is ordinary on ordinary numbers.
- **what can't be fixed** (`h_no_distributive`): no multiplication that's ordinary on ordinary numbers distributes over H's addition on both sides. distributing over `r·(x + |1)` forces `r × |1` to be a pleccative for every `r ≠ 0`. then `(1 + (−1)) × |1` is a pleccative, but `0 × |1 = (0 + 0) × |1` forces `0 × |1` to be ordinary. contradiction.

### I: i·r is the uncertainty

the hypersum of `(+r, −r, |r)` is a ball of radius `r` around 0. so model I's `i·r` can be read as **"center 0, uncertainty r"**. the completed model reports any pile as

```
(Balance, i · smallest total)          e.g.  +5, −4, |10  ↦  |5 + i·4
```

- it gives exactly the stipulated `+r, −r, |r ↦ i·r` (`i_stipulation`)
- with a sign missing, it's ordinary pleccative addition with no `i` part (`i_two_signs`)
- it's order-free, since it only looks at the totals
- multiplying everything by `|1` rotates the answer and keeps the uncertainty (`i_rotate`). scaling by `k` scales both parts (`i_scale`)

the cost from the audit is still there (it isn't blind to three-way cancellation), but now it has a meaning: three-way cancellation is exactly what creates uncertainty.

### the multivalued product: three ways out

1. **weak associativity**, 16 completions. that's the most you can get with `+` as 1 (proved). one of them is the cyclic table with an extra `−` in `H(|,−)`.
2. **drop `+` as 1**: strictly associative completions exist (`route2`), but they're degenerate. the simplest sends almost everything to `+`.
3. **change `H(|,−)` to `{+}`**: that's the cyclic table, strictly associative and single-valued (`route3`).

### spiral: defined

- **a forced choice first** (`spiral_obstruction`): if pleccatives multiply like complex numbers and `|1` acts as their own 1 (`|a × |b = |(ab)`, as in models S and H), then `|1` has to *be* the ordinary 1. so a spiral with `|1 ≠ 1` uses the cyclic convention (`|1 × |1 = −1`).
- **the model**: `s·a ↦ ω^j · a^(1+ik)` (j = 0, 1, 2 for `+`, `|`, `−`). that's the plane's three rays, each twisted into a logarithmic spiral. the twist `z ↦ z·|z|^(ik)` is multiplicative, so the cyclic product is literally complex multiplication (`check_spiral.py`). with `k = 2π/ln 2`, each spiral makes one full turn per doubling.
- **crossings**: the positive real axis is crossed by `+` at sizes `2ⁿ`, by `|` at `2^(n+2/3)` and by `−` at `2^(n+1/3)`. the negative axis is crossed halfway between. crossings respect multiplication, with the usual sign rule (`crossings_multiply`), and no two different pleccative numbers ever land on the same point (`no_collisions`).
- **still a choice**: two spiral points almost never add to a spiral point. snapping to the nearest one is commutative but not associative. a set-valued sum would be the other option.

note that this spiral twists all three signs. the compendium's sketch has `+` and `−` as a straight line with only `|` winding. that version can't keep the cyclic product, because squaring a winding `|` lands off the line, so it would need snapping for multiplication too.

## the details worth knowing

### D: why |6 is impossible, not just "inconsistent with left-to-right"

the compendium noticed that its `|6` disagrees with left-to-right combining (which gives `|9`). it's stronger than that. the pile has totals (5, 4, 10), and by the [hyperaddition](../hyperaddition/hyperaddition.md) parity rule every possible answer has size ≡ 5 + 4 + 10 = 19, i.e. odd. so no bracketing, no reordering and no splitting into pieces can ever produce `|6` (`six_impossible`). the rule that produced it isn't any form of pleccative cancellation.

the compendium's proposed repair, "move with ⊙, keep the old charge if you land on the incoming number's ray, otherwise take the incoming sign", is fine as a definition and gives `|9`, charge − (`example_repair`). but `+5, |10, −4` ends at `|1`, so order still matters. and `+2, −1` and `+3, −2` end in the same state, so the charge doesn't remember enough to undo cancellation.

### S and H: "can a better definition fix this?"

for both, the counterexamples only use rules the compendium actually states. so lean proves the stronger statement: **whatever you choose for the unspecified cases**, S's addition and multiplication stay non-associative and non-distributive, S has no multiplicative identity, and H's multiplication stays non-associative and non-distributive (`no_completion_*`). those gaps aren't where the problems are.

H's addition, on the other hand, is genuinely nice: the integers with an absorbing layer of pleccatives on top. it's associative, commutative, has 0 as identity, and respects the hierarchical order (`add_assoc`, `add_monotone`). pleccatives just have no negatives.

### K and V: the two good escape routes

both are honest hyperfields, and they escape the three-sign no-go in opposite ways:

- **K** makes every element its own negative (`x ⊞ x ∋ 0`). at the sign level it's F₄, where `1 + 1 = 0` and two different nonzero signs add to the third. this is the "minus = plus" route, which is exactly what `minus_collapses` says three cyclic signs are forced into.
- **V** uses six signs, an even number, so `−1` can exist on its own. the three pleccative directions `ω^j` each get a negative `−ω^j`.

neither one is the arms (they're tropical: the bigger size wins outright), but both are solid foundations if you want hyperfield-style pleccatives.

### I: what the indeterminate pole costs

`balance_unique` says a rule that ignores three-way cancellation and agrees with ordinary addition when a sign is missing *has* to be Balance. Balance of `(+r, −r, |r)` is 0. model I wants `i·r` there, so it has to treat `+r, −r, |r` as something more than nothing. that's a coherent choice, but it means piles stop being a good summary of a list (`no_invariant_i_rule`).

### the multivalued product

once + acts as 1, the given entries `H(−,|) = {+}` and `H(|,−) = {+,−}` leave only `H(−,−)` and `H(|,|)` free: 7 × 7 = 49 options. none of them is strictly associative. the 16 weakly associative ones include the cyclic table with `−` added to `H(|,−)`. so the multivalued product can be made to work in the weak sense, and that's the best possible.

## what this means for the compendium

- **solid:** R, O, K, V, H's addition, the orderings warning, and the main arms model.
- **fixed here:** D (pile state, corrected example), H's multiplication (associative version), I (uncertainty reading), the multivalued product (three routes), the spiral (defined).
- **can't be fixed, proved:** distributive multiplication for H, and associativity/identity/distributivity for S under any completion.
- **still needs definitions:** L.
