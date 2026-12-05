# auditing the compendium's provisional models

lean: [`models/`](../../lean/pleccative/models/) (one file per model) · searches: `python/check_models.py`

the compendium lists a dozen alternative or half-finished models. each one was formalized exactly as written, with unstated cases left as "unspecified" instead of guessed. then the stated claims were checked, contradictions searched for, and the question asked: can any way of filling the gaps rescue what fails?

"consistent" below means there's a concrete model in lean that satisfies the stated rules, so the rules can't contradict each other.

## summary

| model | status | the main finding |
|---|---|---|
| **R** binary-tagged reals | ✅ consistent, every claim confirmed | all 4 counterexamples check out. no additive identity, no multiplicative identity (proved for every candidate) |
| **S** sign-reversing | ✅ consistent where specified | every failure (no identity, non-associative + and ×, non-distributive) uses only stated rules, so **no completion can fix them** |
| **O** real pleccation | ✅ well defined | all 7 worked examples confirmed. outputs keep x's sign (proved). new: two pleccations don't commute, `(36|19)|18 = 35` but `(36|18)|19 = 37` |
| **H** hierarchical absorption | ⚠️ addition good, multiplication broken | addition is a commutative, associative, ordered monoid (proved). the stated multiplication can't be associative or distributive under **any** completion. extinction isn't division |
| **D** charged fusion | ❌ the worked example is impossible | from `+5, −4, |10`, the reported `|6` can't come out of **any** cancellation (only `|1 |3 |5 |7 |9` can). the compendium's own repair rule works and gives `|9` with charge −, but it inherits order-dependence and the charge can't recover what cancelled |
| **K** tripod hyperfield | ✅ consistent, a real hyperfield | associative, reversible, every element its own negative (kernel: sizes ≤ 2; python: ≤ 5). it's the tropical version of the 4-element field F₄ |
| **V** six-sign valued | ✅ consistent, a real hyperfield | the 7-element sign table is associative, reversible, distributive, with unique negatives (all checked). six signs means it has an honest −1 |
| **I** indeterminate pole | ⚠️ consistent only with a cost | the three-at-once rule `+r, −r, |r → i·r` forces giving up "three-way cancellation counts as nothing" (proved). an absorbing `i` can't distribute |
| **multivalued product** | ⚠️ can't be strictly associative | if + acts as 1, there are 49 ways to fill the table. **none** is strictly associative and 16 are weakly associative (kernel-checked; python searched all 823 543 fillings) |
| **orderings** | ✅ the compendium's warning confirmed | cyclic dominance can't be transitive, and it contradicts the intermediate order on `|1` vs `+1`, so they can't be one relation (proved) |
| **L** Lie-theoretic | — nothing to check yet | no operations are defined. its one concrete claim (with α+β+γ = 0, exponents only see ℝ³/(1,1,1)) is `to_plane_triple`, and the plane and the circulant matrices are working models |
| **spiral** | — nothing to check yet | no parameterization or arithmetic is defined |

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

- **solid:** R, O, K, V, H's addition, and the main arms model.
- **needs rewriting:** D's worked example (wrong value), H's multiplication, and S's multiplication and addition laws.
- **needs definitions before anything can be said:** L and the spiral.
