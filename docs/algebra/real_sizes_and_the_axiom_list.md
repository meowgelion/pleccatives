# real sizes, and one axiom list

lean: [`tests/lean_mathlib/`](../../tests/lean_mathlib/pleccative_real/) (uses mathlib) · walkthrough: [`paper/walkthrough.pdf`](../../paper/walkthrough.pdf) · checks: `python/check_real.py`, `tests/gap/real_addons.g`, `tests/pari/real_addons.gp`, `c/real_check.c`

the core proofs in `tests/lean/` use whole-number sizes, because then plain lean and `omega` can do everything. that left two gaps: the real-number versions, and the lack of one definition everything else falls under. both are closed now. they live in a separate package so the core stays small and quick to build.

## real sizes

a number is a sign and a real size ≥ 0, with every size-0 number being the same zero. same combination rule as before.

| result | whole sizes (`tests/lean/`) | real sizes (`tests/lean_mathlib/`) |
|---|---|---|
| associator theorem: brackets matter iff three rays and middle < outer sum | `arms.assoc_of` | `pleccative_real.assoc_of` (same statement) |
| no associative addition where +1 has two cancellers | `no_assoc_addition` | `pleccative_real.no_assoc_addition` |
| what an associative shadow can remember | parity only (`envelope`) | **nothing** (`envelope_trivial`): halve any size and it's gone |
| the pile can vanish iff the totals form a triangle | plus even perimeter | no parity condition |
| the hypersum is a ball of radius min total around Balance | every other point | the **whole** closed ball (`hyper_ball`) |
| Balance is reachable | iff the smallest total is even | **always** (`balance_in_hyper`) |
| every bracketing lands in the hypersum / every point is a bracketing | needs splitting into units | no splitting needed (`sound`, `complete`) |
| Balance is the only fair single answer | `balance_unique` | `pleccative_real.balance_unique` |
| model I, (Balance, i·radius): scaling | by whole numbers | by **any** real k > 0 (`i_scale`), plus `i_rotate` |

the parity conditions were the only difference, and they all come from the same place: over the integers you can't cancel half a unit.

## one axiom list: the pleccative hyperfield

ordinary addition can't be fixed. multivalued addition can be associative, though, and that's what a hyperfield is. a **pleccative hyperfield** is:

1. a commutative, associative multivalued addition `x ⊞ y` with `0 ⊞ x = {x}`
2. unique negatives: `0 ∈ x ⊞ y` exactly when `y = −x`
3. reversible: `z ∈ x ⊞ y` gives `y ∈ z ⊞ (−x)`
4. a commutative multiplication with 1, `0·x = 0`, inverses for everything nonzero
5. distributive: `t ∈ x ⊞ y` gives `a·t ∈ a·x ⊞ a·y`
6. a turn `w` with `w³ = 1` and `w ≠ 1`. the three rays through x are x, w·x, w²·x.

1–5 is the usual hyperfield (krasner, viro, baker–bowler). 6 is the pleccative part. it's `plec_hyperfield` in [`algebra.lean`](../../tests/lean_mathlib/pleccative_real/algebra.lean).

### what every one of them satisfies

- `(−1)·(−1) = 1` and `−x = (−1)·x`
- 1, w, w² are three different things
- **the turn never cancels 1**: `0 ∉ 1 ⊞ w` and `0 ∉ 1 ⊞ w²` (`turn_never_cancels`)
- the real −1 is either 1 itself, or a new sign, and then ±1, ±w, ±w² are six different signs (`minus_is_one_or_new`, `six_signs`)

the third one is the punchline. "+1 cancels both −1 and |1" is exactly what no hyperfield can have. so the arms aren't a broken hyperfield. they're the thing hyperfields have to give up, and the last item says there are only two ways to give it up.

### three that exist

| | elements | +1 cancels | −1 is | the price |
|---|---|---|---|---|
| **F₄** | 0 and three signs | only +1 | 1 | minus is plus |
| **V** | 0 and six signs ±wʲ | only −1, a fourth sign | new | six signs, not three |
| **K** | 0 and (sign, real size > 0) | only +1 | 1 | minus is plus |
| the arms with ⊙ | 0 and (sign, size) | −1 and \|1 | (two of them) | not associative |

F₄ and V are small enough for the lean kernel to check every case. K is infinite, and the hard part was associativity of its multivalued addition for every real size. the integer files could only check sizes ≤ 2. the trick (`lhs_iff`): both bracketings equal one symmetric **three-term sum**. take the biggest size m among x, y, z and add up the signs that reach m in F₄. if that's a sign s you get s·m, and if it's 0 you get everything smaller than m. that description doesn't care about order, so the brackets don't either.

## checked how

every statement above is proved in lean, then rechecked by separate code:

- **python** (`check_real.py`): exact fractions. 100 000 random associator triples, 20 000 random piles against the ball, sound and complete with random trees, I's scaling and rotation, K on 4096 grid triples, V and F₄ exhaustively.
- **gap** (`real_addons.g`): the same with gap's rationals, K exhaustively for sizes 0..4, F₄ as gap's own `GF(4)`.
- **pari/gp** (`real_addons.gp`): rationals, plus the associator theorem on 30 000 random **60-digit reals** (not fractions).
- **c** (`real_check.c`): every triple on a grid of quarter sizes (421 875 for the associator, 368 475 pile/point pairs for the ball), exact because doubles hold quarters exactly.
- **latex** (`check_tex_tags.py`): every `[Lean: …]` tag in both papers names a declaration that exists. latex can't check math, but this keeps the paper honest about where the proofs are.

each script was also run with one statement deliberately broken, and each one failed.
