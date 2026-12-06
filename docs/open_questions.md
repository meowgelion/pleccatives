# open questions

the ones still open come first, roughly in order of how much i want to know them. answered ones are at the bottom, with where the answer lives.

## open

1. **bracket game for n ≥ 4.** exactly which hypersum points can you hit by bracketing the numbers you were given, without splitting them? see [bracket_game](hyperaddition/bracket_game.md). three numbers is solved: always the sphere (`three_on_sphere`).

2. **how big is a random bracketing?** uniformly random bracketings of n random numbers grow very slowly (about 2.3, 4.3, 6.1, 7.3 for n = 10 … 10 000), maybe logarithmically. random pairwise merging grows like n^0.3 or so. neither is proved. see [random_bracketings](hyperaddition/random_bracketings.md).

3. **the fold's law for other sizes.** with Exp(1) sizes the running total settles to Exp(1/3) (proved algebra plus checks). with uniform sizes it settles too (mean ≈ 0.99), but what's the limit?

4. **hypersum of hypersums.** hyperaddition is genuinely n-ary. is there a nice algebraic structure that captures "piles plus evaluation" (a monoid with a multivalued valuation to the tripod) where the ball theorem is a standard result in disguise?

5. **subtraction as a set.** `x − y` has one or two answers. it looks like the hyperstructure literature's "reversibility" axiom, except with two reverses. tropical pleccatives have exactly two cancellers per element and are associative, so is there a "two-negative hypergroup" theory they fit into?

6. **other sizes.** with sizes in an ordered group A, the associative shadow should be A/2A. is there a ball theorem with sizes in ℤ² or something weirder?

7. **pleccative matroids.** tracts need a unique negative. is "the three plücker products form a triangle" a good replacement? see [hyperfields_and_tropical](hyperfields/hyperfields_and_tropical.md).

8. **polynomials over V and over tropical pleccatives.** K's roots and multiplicities are understood (newton polygon plus F₄, gunn's theorem). V is a finite sign hyperfield with six signs: is there a descartes-style rule for it? tropical pleccatives aren't a hyperfield, so what's a good notion of multiplicity there?

9. **order-3 trig.** addition formulas for the three parts of `exp(t·p)`, and the geometry of the surface `a³ + b³ + c³ − 3abc = 1`. see [ideas](ideas.md).

10. **faster storage.** can thirds addition be done in fewer instructions than the current mask version, maybe with a single carry trick? is there a layout where the arms automorphisms are all one instruction?

11. **the rotating collatz map.** are `+1 → |2 → |1 → −2 → −1 → +4 → +2` and the 31-step cycle through `+41` the only cycles? see [collatz](fun/collatz.md).

12. **mirror-breaking multiplications.** for each of the 8 associative tables with + as 1 that break the |/− mirror, what's the best "partial distributivity" you can get? is there a natural multivalued product that distributes *and* breaks the mirror?

## answered

- **real-number lean.** done with mathlib in `tests/lean_mathlib/`: the associator theorem, the ball (no parity), Balance always reachable, sound and complete, the envelope is trivial. see [real_sizes_and_the_axiom_list](algebra/real_sizes_and_the_axiom_list.md).
- **where do random bracketings land?** not near the edge. relative to the ball they end up near the center, because they stay near 0 while the ball grows. three numbers always hit the sphere. the left fold has a stationary law, Exp((k − 2)/k) for k signs. see [random_bracketings](hyperaddition/random_bracketings.md).
- **calculus on the arms.** the integral is a ball of radius min(∫g₊, ∫g₋, ∫g|). a continuous function that never hits 0 stays on one ray, so its integral is a single number. see [calculus_on_the_arms](hyperaddition/calculus_on_the_arms.md).
- **tropical pleccatives in general.** associative for all real sizes, with a closed form for any list. see [hyperfields_and_tropical](hyperfields/hyperfields_and_tropical.md).
- **exponents, reciprocals, roots, fractions.** with the cyclic product: one reciprocal each, fractions add by cross-multiplying, n-th roots are unique when 3 ∤ n and come in threes (positives only) when 3 | n, rational exponents need a denominator prime to 3. see [reciprocals_and_fractions](algebra/reciprocals_and_fractions.md) and [exponents_and_roots](algebra/exponents_and_roots.md).
- **polynomials over K.** roots: sizes from the newton polygon, signs from the F₄ initial form. multiplicities agree with gunn's theorem on every case checked. see [polynomials_over_k](algebra/polynomials_over_k.md).

if you solve one, open a PR or just tell me.
