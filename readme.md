# pleccative

what happens if numbers get a third sign?

besides `+` and `−` there's `|`, read "pleccative" ("plec" for short). `|3` is plec three. a number has exactly one sign, and `−|3` means nothing, same as `−+3`. picture three rays glued together at one zero:

```
            |
            |
            0 ------- +
           /
          −
```

this repo works out what actually holds for these numbers. it sits next to the compendium doc (*pleccative numbers: theories, axioms and open problems*). it's for fun, but the math is meant to be right. so the claims are proved in lean 4 (no `sorry`, standard axioms only; whole-number sizes in `lean/`, real sizes with mathlib in `lean_mathlib/`), checked by brute force in python, and the computer side is a c library tested on billions of cases. the big counts, the number theory and the whole [model audit](docs/checks/compendium_models.md) are cross-checked a third way in gap and pari/gp ([gap_and_pari](docs/checks/gap_and_pari.md)).

## the rules

1. same sign: add the sizes. `|1 + |2 = |3`.
2. different signs: the bigger size wins by the difference, and a tie is 0. `|5 + 4 = |1`, `|4 + 5 = 1`, `|4 + (−4) = 0`.

a pleccative is contrarian: it acts negative against positives and positive against negatives. nothing makes `+` special. all six ways of relabelling the three signs are symmetries.

once all three signs show up, brackets matter:

```
(|5 + 4) + (−4)  = −3
(4 + (−4)) + |5  = |5
(|5 + (−4)) + 4  = 3
```

## does addition work?

on any two rays, perfectly: they're just the number line. on all three, no ordinary associative addition can exist. one-line proof: in anything associative with a zero, a number has only one opposite, and `+1` has two (`−1` and `|1`). so something has to give:

| give up | get | page |
|---|---|---|
| associativity | the arms. brackets matter only when the middle number is smaller than the outer two combined | [the_arms](docs/basics/the_arms.md) |
| one answer | **hyperaddition**: the sum is a set, and it never depends on brackets | [hyperaddition](docs/hyperaddition/hyperaddition.md) |
| two-way cancelling | the plane: `+1 + (−1) + |1 = 0`. associative, and it's ℂ in disguise | [the_plane_and_sign_shadow](docs/algebra/the_plane_and_sign_shadow.md) |
| binary-ness | **combination** = Balance, the one fair single answer | [hyperaddition](docs/hyperaddition/hyperaddition.md#combination-the-single-valued-version) |
| exact sizes | **tropical pleccatives**: the bigger size wins. associative | [hyperfields_and_tropical](docs/hyperfields/hyperfields_and_tropical.md) |
| one of +1's opposites | a **pleccative hyperfield** (one axiom list). proved: K, V and F₄ are examples, and every example loses one opposite | [real_sizes_and_the_axiom_list](docs/algebra/real_sizes_and_the_axiom_list.md) |

## main results

- **exactly when brackets matter.** three different rays *and* middle size < outer sizes combined. the two answers land `2·min(a, b, c, a + c − b)` apart. with random signs and sizes it happens 5/27 of the time.
- **hyperaddition is a ball.** put everything on a pile with totals `P, N, Q`. the possible answers form a ball of radius `min(P, N, Q)` around the Balance answer. the pile can vanish exactly when `P, N, Q` are the sides of a triangle. every bracketing lands in the ball, and with splitting allowed, bracketings fill it.
- **the only thing you can count is parity.** any associative "shadow" of integer pleccative addition only sees even/odd. over the reals it sees nothing (proved with mathlib).
- **real sizes, proved.** everything above also holds with real sizes, minus the parity conditions: the ball is a whole ball and Balance is always reachable. → [real_sizes_and_the_axiom_list](docs/algebra/real_sizes_and_the_axiom_list.md)
- **one axiom list.** a *pleccative hyperfield* is a hyperfield with a turn `w`, `w³ = 1`. in every one of them **+1 never cancels |1**, so "+1 has two cancellers" is exactly what has to go. it goes one of two ways: minus is plus (F₄, and K with real sizes, both proved to be examples) or six signs instead of three (V, also proved). → same doc, and [walkthrough.pdf](paper/walkthrough.pdf) builds it all from the axioms up
- **the arms is the tropical line.** it's literally the tropical line from tropical geometry. sizes forget into viro's triangle hyperfield. baker–bowler tracts fail on exactly one axiom: the unique negative.
- **subtraction:** `|2 − |1 = |1` and `|1 − |2 = ±1` (both, provably no fair way to pick one).
- **multiplication:** a sign table distributes over pleccative addition exactly when it's a latin square. with + as 1, **cyclic is the only one** (`(−)(−) = |`), and it makes | and − mirror twins. to make them genuinely different you have to drop the 1 or drop distributivity. all 19 683 tables classified. → [multiplication_tables](docs/algebra/multiplication_tables.md)
- **exponents and roots:** exponent laws force `2^(|n) = 2^(−n)` and then collapse to 1. in the cyclic world `√(−1) = |1`, and +1 has three cube roots. → [exponents_and_roots](docs/algebra/exponents_and_roots.md)
- **collatz:** the obvious pleccative collatz is two copies of the ordinary one (proved). the "tripling turns the ray" version is new, with cycles of length 7 and 31 (no others up to 10⁶ on any ray). all its variants are relabellings of it (proved). → [collatz](docs/fun/collatz.md)
- **n signs:** same associator theorem, the polygon inequality instead of the triangle one. three is the last case where the multiplication is forced. for five signs there are 6 multiplications, and the only commutative one is the cyclic group. **n signs fit b bits exactly iff the order of 2 mod n divides b** (proved for 3, 5, 7, 15, 17), so two signs never fit (that's why two's complement is lopsided) and three always do. → [n_signs_and_orders](docs/generalizations/n_signs_and_orders.md)
- **matrices:** `2^(|1) = 1.05566 + 0.70278·p + 0.24156·p²` is correct, and it satisfies `a³+b³+c³−3abc = 1`. but matrix addition is pile addition, and no matrices can do pleccative addition. → [matrices](docs/algebra/matrices.md)
- **the compendium's dynamics threshold `√(9+6√3)/4` is right.** it's the root of `256r⁴ − 288r² − 27`. → [checking_the_compendium](docs/checks/checking_the_compendium.md)

![hypersum balls](figures/hypersum_balls.svg)

## storing pleccatives in bits

no bit layout lets a normal (associative) adder do pleccative addition. that's a theorem, so every encoding has to compare sizes. the best layout i found is **thirds**: in n bits, `0`, then `+1..+M`, `|1..|M`, `−1..−M` with `M = (2ⁿ−1)/3 = 0x55…55`. it fits 8/16/32/64/128 bits with zero waste, because 3 divides 2ⁿ − 1 for even n. the add/mul/rotate/divide algorithms are proved correct in lean, and the c library is tested exhaustively at 8 and 16 bits. thirds runs at about **1.2× plain integer addition**. the separate-flag idea runs at 2.2× to 18×. → [bits_and_bytes](docs/computing/bits_and_bytes.md)

**every version of every operation, side by side: [variations](docs/variations.md).**

**the compendium's provisional models (R, S, O, H, D, K, V, I, the multivalued product, orderings, L, spiral), each formalized and checked: [compendium_models](docs/checks/compendium_models.md).** short version: R, O, K, V and H's addition hold up. D, I, the multivalued product and H's multiplication are fixed (with proofs of exactly what each fix costs). the spiral is now defined. what can't be fixed is proved: a distributive multiplication for H, and S's laws under any completion.

## layout

```
readme.md
paper/             pleccative.tex/.pdf: the 6-page paper. walkthrough.tex/.pdf: everything from the axioms up
                   (upload the folder to overleaf)
docs/
  basics/          the_arms, why_addition_breaks
  hyperaddition/   hyperaddition, bracket_game
  algebra/         subtraction_and_multiplication, multiplication_tables, exponents_and_roots,
                   the_plane_and_sign_shadow, matrices, real_sizes_and_the_axiom_list
  hyperfields/     hyperfields_and_tropical
  computing/       bits_and_bytes
  generalizations/ n_signs_and_orders
  fun/             collatz
  checks/          checking_the_compendium, gap_and_pari, compendium_models
  variations.md    every version of every operation in one table
  ideas.md         more math + fun things to build
  open_questions.md
lean/              lean 4 proofs, core lean only (no mathlib)
  pleccative/
    basic.lean            the arms, examples, commutativity
    normal.lean           normal form `of s n` + the one lemma everything uses
    assoc.lean            exactly when brackets matter, two rays = ℤ
    no_go.lean            no associative addition, minus collapses
    parity.lean           the envelope: parity is all that survives
    hyper.lean            hyperaddition: triangles, soundness, completeness, the ball
    symmetry.lean         relabelling, scaling, cyclic multiplication distributes
    sign_hypergroup.lean  the sign shadow is an associative hypergroup
    plane.lean            eisenstein integers, piles → plane
    questions.lean        subtraction, Balance is unique, no group with (−)(−)=+
    bits.lean             no two's complement, the thirds encoding, division
    hyperfields.lean      triangle hyperfield, associator gap, tracts
    circulant.lean        matrices: circulant ring, det, mass/plane, mandelbrot split
    tropical.lean         tropical line, hilbert distance, tropical pleccatives
    bracket_game.lean     three numbers on three rays, solved
    kim.lean              comparison with kim's three-sign hypernumbers
    sign_tables.lean      all sign multiplications: distributive = latin, cyclic is unique
    exponents.lean        exponent collapse, square and cube roots, powers
    collatz.lean          pleccative collatz = ordinary collatz twice; the rotating one's cycles
    order_and_n_signs.lean  no compatible order; which numbers of signs fit in bits
    bit_widths.lean       n signs fit b bits ⟺ order of 2 mod n divides b (n = 3, 5, 7, 15, 17)
    models/               the compendium's models: model_r, _s, _o, _h, _d, _k, _v, _i, _misc,
                          plus model_fixes (d, h, i, multivalued) and model_spiral
lean_mathlib/      the add-on, with mathlib and real sizes (separate package so lean/ stays small)
  pleccative_real/
    arms.lean             real arms, associator theorem, no-go, the envelope is trivial
    hyper.lean            triangles, the ball (no parity), Balance always reachable, sound, complete
    model_i.lean          (Balance, i·radius) with real scaling and rotation
    signs.lean            cyclic sign product, F₄
    algebra.lean          the pleccative hyperfield and what every one satisfies
    finite.lean           F₄ and V are pleccative hyperfields
    model_k.lean          K with real sizes is one (associativity via the three-term sum)
c/                 plec.h (the library), test.c, bench.c, bench_results.txt, pyshim.c, real_check.c
python/            arms.py (reference), check_*.py (incl. check_pari.py, check_real.py, check_tex_tags.py),
                   variations.py, collatz.py,
                   n_signs.py, n_sign_encoding.py, bracket_game.py, make_figures.py
gap/               checks.g (cross-checks), five_signs.g (the 6 five-sign multiplications), models.g (model audit),
                   real_addons.g (the mathlib add-on)
pari/              models.gp (model audit), real_addons.gp (the add-on), run.py (runs a .gp file through cypari2)
figures/
```

## running it

```
cd lean && lake build                       # needs elan; toolchain pinned to lean 4.24.0
cd lean_mathlib && lake exe cache get && lake build   # the add-on: downloads mathlib (~5 GB), then about a minute

cd c && cc -O2 -o test test.c && ./test     # 977M checks; full16=1 ./test for the 16-bit sweep
cc -O3 -march=native -o bench bench.c && ./bench

cd python
python3 check_all.py
python3 check_hyperfields.py
python3 check_matrices.py                   # needs mpmath
python3 check_ideas.py
python3 variations.py && python3 collatz.py && python3 n_signs.py
cc -O2 -shared -fPIC -o ../c/libplecshim.so ../c/pyshim.c && python3 check_c_vs_python.py
pip install cypari2 && python3 check_pari.py   # pari/gp cross-checks

python3 n_sign_encoding.py && python3 collatz.py 1000000 && python3 check_models.py && python3 check_spiral.py

python3 check_real.py && python3 check_tex_tags.py   # the add-on; the tag check needs lean_mathlib built
cd c && cc -O2 -o real_check real_check.c && ./real_check

cd gap && gap -q checks.g && gap -q five_signs.g && gap -q models.g && gap -q real_addons.g   # needs gap 4.12+
cd pari && python3 run.py models.gp && python3 run.py real_addons.gp   # or gp -q models.gp etc

cd paper && pdflatex pleccative.tex && pdflatex walkthrough.tex   # or upload paper/ to overleaf
```

## git

the repo uses sha-256 object ids (not the old sha-1). you need git 2.29 or newer, and 2.42+ is better.

```
git clone https://github.com/meowgelion/c-pleccatives
cd c-pleccatives
git rev-parse --show-object-format   # sha256
```

## honesty section

- the core lean proofs use integer sizes (so plain lean + `omega` can do it). the real-number versions, the axiom list and its three examples are in `lean_mathlib/`, which needs mathlib. everything there is proved too, but it's a separate build.
- a few things are checked rather than proved: the 5/27 probability, the n-sign results (python + gap), the collatz cycle search, the dynamics threshold (paper + sympy), tropical pleccative associativity beyond size 3 (K's is proved for all sizes now, but tropical pleccatives tie differently), the bracket-game table, and everything in [ideas](docs/ideas.md) marked "checked".
- not new: unique inverses in monoids, the plane (it's golden's polysign / ℂ), the sign hyperfield, viro's triangle hyperfield, roots-of-unity filters, symmetrical components, higman's theorem. new-to-the-compendium, as far as i know: everything in "main results" except the dynamics number. i haven't done a real literature search.
- couldn't reproduce the compendium's "147 failures out of 484 ordered pairs".
