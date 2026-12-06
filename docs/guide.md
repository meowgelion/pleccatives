# guide: layout, running, git

## layout

```
readme.md          the front page
paper/             pleccative.tex/.pdf: the 6-page paper. walkthrough.tex/.pdf: everything from the axioms up
                   (upload the folder to overleaf)
docs/
  basics/          the_arms, why_addition_breaks
  hyperaddition/   hyperaddition, bracket_game, random_bracketings, calculus_on_the_arms
  algebra/         subtraction_and_multiplication, multiplication_tables, reciprocals_and_fractions,
                   exponents_and_roots,
                   the_plane_and_sign_shadow, matrices, real_sizes_and_the_axiom_list,
                   polynomials_over_k
  hyperfields/     hyperfields_and_tropical
  computing/       bits_and_bytes
  generalizations/ n_signs_and_orders
  fun/             collatz
  checks/          checking_the_compendium, gap_and_pari, compendium_models
  all_results.md   every result in one list
  guide.md         this file
  variations.md    every version of every operation in one table
  ideas.md         more math + fun things to build
  open_questions.md
tests/             the proofs and the independent checks
  lean/            lean 4 proofs, core lean only (no mathlib)
    pleccative/
      basic.lean            the arms, examples, commutativity
      normal.lean           normal form `of s n` + the one lemma everything uses
      assoc.lean            exactly when brackets matter, two rays = ℤ
      no_go.lean            no associative addition, minus collapses
      parity.lean           the envelope: parity is all that survives
      hyper.lean            hyperaddition: triangles, soundness, completeness, the ball
      symmetry.lean         relabelling, scaling, cyclic multiplication distributes, absorbing can't divide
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
  lean_mathlib/    the add-on, with mathlib and real sizes (separate package so lean/ stays small)
    pleccative_real/
      arms.lean             real arms, associator theorem, no-go, the envelope is trivial
      hyper.lean            triangles, the ball (no parity), Balance always reachable, sound, complete
      model_i.lean          (Balance, i·radius) with real scaling and rotation
      signs.lean            cyclic sign product, F₄
      algebra.lean          the pleccative hyperfield and what every one satisfies
      finite.lean           F₄ and V are pleccative hyperfields
      model_k.lean          K with real sizes is one (associativity via the three-term sum)
      tropical.lean         tropical pleccatives: associative for all real sizes, two cancellers
      poly_k.lean           sums of many terms in K, roots of polynomials, x³ + 1
      bracketings.lean      three numbers land on the sphere; the fold's stationary rate
      calculus.lean         continuous + never 0 ⇒ one ray ⇒ single-valued integral
      powers.lean           reciprocals, fractions, whole powers, n-th roots, no rational powers of |1
  gap/             checks.g (cross-checks), five_signs.g (the 6 five-sign multiplications), models.g (model audit),
                   real_addons.g (the mathlib add-on), research.g, poly_k.g, powers.g
  pari/            models.gp (model audit), real_addons.gp (the add-on), research.gp, poly_k.gp, powers.gp,
                   run.py (runs a .gp file through cypari2)
c/                 plec.h (the library), test.c, bench.c, bench_results.txt, pyshim.c, real_check.c,
                   research_check.c, powers_check.c
python/            arms.py (reference), check_*.py (incl. check_pari.py, check_real.py, check_tex_tags.py,
                   check_poly_k.py, check_research.py, check_powers.py),
                   variations.py, collatz.py,
                   n_signs.py, n_sign_encoding.py, bracket_game.py, make_figures.py
figures/
```

## running it

everything below is optional; each check prints `all good.` or stops with a FAIL line.

```
cd tests/lean && lake build                 # needs elan; toolchain pinned to lean 4.24.0
cd tests/lean_mathlib && lake exe cache get && lake build   # the add-on: downloads mathlib (~5 GB), then a few minutes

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

python3 check_real.py && python3 check_tex_tags.py   # the add-on; the tag check needs tests/lean_mathlib built
python3 check_poly_k.py && python3 check_research.py  # newer research (check_poly_k writes the cases for pari and gap)
python3 check_powers.py                     # reciprocals, fractions, powers, roots (add "vectors FILE" to write the rust test vectors)
cd c && cc -O2 -o real_check real_check.c && ./real_check
cc -O2 -o research_check research_check.c -lm && ./research_check
cc -O2 -o powers_check powers_check.c && ./powers_check

cd tests/gap && for f in checks five_signs models real_addons research poly_k powers; do gap -q $f.g; done   # gap 4.12+
cd tests/pari && for f in models real_addons research poly_k powers; do python3 run.py $f.gp; done   # or gp -q $f.gp

cd paper && pdflatex pleccative.tex && pdflatex walkthrough.tex   # or upload paper/ to overleaf
```

## git

the repo uses sha-256 object ids (not the old sha-1). you need git 2.29 or newer, and 2.42+ is better.

```
git clone https://github.com/meowgelion/pleccatives
cd pleccatives
git rev-parse --show-object-format   # sha256
```

## honesty section

- the core lean proofs use integer sizes (so plain lean + `omega` can do it). the real-number versions, the axiom list and its three examples are in `tests/lean_mathlib/`, which needs mathlib. everything there is proved too, but it's a separate build.
- a few things are checked rather than proved: the 5/27 probability, the n-sign results (python + gap), the collatz cycle search, the dynamics threshold (paper + sympy), the bracket-game table, the growth of random bracketings, the fold's law beyond the algebra (the density integrals are checked by sympy and pari, not lean), polynomial multiplicities over K (computed, and matching gunn's theorem, not proved in lean), and everything in [ideas](ideas.md) marked "checked".
- not new: unique inverses in monoids, the plane (it's golden's polysign / ℂ), the sign hyperfield, viro's triangle hyperfield, roots-of-unity filters, symmetrical components, higman's theorem. new-to-the-compendium, as far as i know: everything in "main results" except the dynamics number. i haven't done a real literature search.
- couldn't reproduce the compendium's "147 failures out of 484 ordered pairs".
