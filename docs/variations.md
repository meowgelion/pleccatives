# every variation in one place

all the different ways of doing each operation that the compendium or this repo has come up with, with what each one gives up and where it's worked out. "lean" means proved, "checked" means brute force / numerics.

## addition (two numbers)

| version | rule | keeps | gives up | page |
|---|---|---|---|---|
| **arms** (default) | bigger size wins by the difference | single answer, commutative, any two rays = ℤ | associativity (exactly characterized) | [the_arms](basics/the_arms.md) |
| plane | vectors at 120°, `+1 + (−1) + |1 = 0` | associative group (ℂ) | two-way cancelling | [the_plane_and_sign_shadow](algebra/the_plane_and_sign_shadow.md) |
| piles / matrices | keep the totals, never cancel | associative, plus multiplication | cancelling entirely | [matrices](algebra/matrices.md) |
| sign shadow | only track signs | associative hypergroup | sizes | [the_plane_and_sign_shadow](algebra/the_plane_and_sign_shadow.md) |
| tropical pleccatives | bigger size wins outright, ties are multivalued | associative | exact sizes | [hyperfields_and_tropical](hyperfields/hyperfields_and_tropical.md) |
| kim's Λ | Λ absorbs `±` | Λ is its own negative | the symmetry between the three signs | [hyperfields_and_tropical](hyperfields/hyperfields_and_tropical.md) |

no version can be associative with zero as identity and keep both `+1 + (−1) = 0` and `+1 + |1 = 0` (lean, `no_assoc_addition`).

## adding many numbers

| version | answer | note | page |
|---|---|---|---|
| a bracketing | one number, depends on brackets | always inside the hypersum | [bracket_game](hyperaddition/bracket_game.md) |
| **hyperaddition** | the set of everything the pile can cancel to | a ball of radius = smallest total; the n-sign version uses the polygon inequality | [hyperaddition](hyperaddition/hyperaddition.md) |
| **balance / combination** | center of the ball | the only fair single answer (lean) | [hyperaddition](hyperaddition/hyperaddition.md) |
| tug | near edge of the ball | not invariant under three-way cancelling | same |
| coalition | far tip on the middle ray | only when the totals make a triangle | same |
| bracketings after splitting | all of the ball | proved equal to the hypersum (lean) | same |

## subtraction

| version | `|1 − |2` | note | page |
|---|---|---|---|
| **"what do I add to get back"** | `±1` (both) | provably no fair single pick | [subtraction_and_multiplication](algebra/subtraction_and_multiplication.md) |
| add the opposite | `±1` again | `|2` has two opposites | same |
| prefer ordinary | `−1` or `+1` by convention | only works if you're fine breaking the +/− symmetry | same |

## multiplication of signs

19 683 possible tables. distributive ⟺ latin square (12 of them). with + as 1, only cyclic distributes (lean).

| version | + is 1 | assoc | divide | distributive | \| and − mirror twins | page |
|---|---|---|---|---|---|---|
| **cyclic** | yes | yes | yes | yes | yes | [multiplication_tables](algebra/multiplication_tables.md) |
| absorbing | yes | yes | no | no | no | same |
| steiner | no | no | yes | yes | yes | same |
| quasigroup `2−x−y` | no | no | yes | yes | no | same |
| multivalued (compendium) | — | — | — | not established | — | open |

## exponents

| version | `2^(|1)` | note | page |
|---|---|---|---|
| exponent laws over arms addition | forced = `2^(−1)` = `2^(+1)`… collapses | lean: `exp_collapse` | [exponents_and_roots](algebra/exponents_and_roots.md) |
| repeated multiplication | mirror of `2^(−1)` (cyclic) | different only if the table breaks the mirror | same |
| matrix exponential | `1.05566 + 0.70278p + 0.24156p²` | `2^(−1)` is its mirror, not 1/2 | [matrices](algebra/matrices.md) |
| plane | `2^ω ≈ 0.5835 + 0.3994i` | the plane half of the matrix answer | [checking_the_compendium](checks/checking_the_compendium.md) |

roots (cyclic): `√(−1) = |1`, `√(|1) = −1`, and the cube roots of `+1` are `+1, |1, −1` (lean). in general one n-th root when 3 ∤ n, and three or none when 3 | n (lean, mathlib).

## reciprocals

| version | `1/|2` | note | page |
|---|---|---|---|
| **cyclic** | `−½` (unique) | fractions add by cross-multiplying | [reciprocals_and_fractions](algebra/reciprocals_and_fractions.md) |
| absorbing | none | `|n · y` is never `+1` (lean) | same |

## storage

| version | range per ray (8-bit) | speed vs int (mixed data) | page |
|---|---|---|---|
| **thirds** (`0x55` blocks) | 85 | 1.2× | [bits_and_bytes](computing/bits_and_bytes.md) |
| tag (2-bit sign) | 63 + an error code | 1.1× | same |
| idea 1 (two's complement + plec window) | 63/64 | ~20× (2.4× on ordinary data) | same |
| idea 3 (separate flag) | needs a bigger word | ~18× (2.2× on ordinary data) | same |
| pile accumulator (for sums) | 3 counters | 1.1–1.4 ns/number vs 5.9 for one at a time | same |

no encoding can make an associative adder do pleccative addition (lean, `no_twos_complement`).

## collatz

| version | what it is | page |
|---|---|---|
| `3x + 1`, ray kept | two copies of ordinary collatz (lean) | [collatz](fun/collatz.md) |
| `3x + |1` or `3x + (−1)` | the same, rays relabelled | same |
| `|3·x + 1` (ray turns) | new map, cycles of length 7 and 31 found | same |
