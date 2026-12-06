# open questions

Things I'd like to know, roughly in order of how much I want to know them.

1. **Bracket game for n ≥ 4.** Exactly which hypersum points can you hit by bracketing the numbers you were given, without splitting them? See [bracket_game](hyperaddition/bracket_game.md). Three numbers is solved.

2. **Real-number Lean.** Port the main theorems to real sizes (probably with Mathlib, over any linearly ordered field). The algebra is identical, minus the parity conditions, so this is mostly plumbing. The ball theorem over ℝ would be nice to have formally.

3. **Hypersum of hypersums.** Hyperaddition is genuinely n-ary. Is there a nice algebraic structure that captures "piles plus evaluation" (something like a monoid with a multivalued valuation to the tripod) where the ball theorem is a standard result in disguise?

4. **Probability.** If you pick a random bracketing of a random list, where in the ball do you land? The compendium asks about "last-word probabilities". It seems like the answer should concentrate near the edges, since bracketings like the edges (see the three-number case).

5. **Calculus on the Arms** (the compendium's Q001–Q005). With hyperaddition, maybe a set-valued integral is natural. A Riemann sum of an Arms-valued function would be a hypersum, i.e. a ball. Does the radius go to 0 when the function is continuous and doesn't cross 0? (Feels like yes.)

6. **Subtraction as a set.** `x − y` has one or two answers. What's the nicest algebraic description of `(Arms, +, −)` with set-valued minus? It looks a lot like the hyperstructure literature's "reversibility" axiom, except with two reverses.

7. **Other sizes.** With sizes in an ordered group `A`, the associative shadow should be `A/2A`. Is there a version of the ball theorem with sizes in ℤ² or something weirder?

8. **Pleccative matroids.** Tracts need a unique negative. Is "the three Plücker products form a triangle" a good replacement? See [hyperfields_and_tropical](hyperfields/hyperfields_and_tropical.md).

9. **Tropical pleccatives, in general.** Associativity is kernel-checked up to size 3 and argued on paper in general. Model K, a close cousin (ties go to the third ray instead), is now proved associative for all real sizes in `lean_mathlib/model_k.lean`, by showing both bracketings equal a symmetric three-term sum. The same trick should work here. Tropical pleccative polynomials are still open.

10. **Order-3 trig.** Addition formulas for the three parts of `exp(t·p)`, and the geometry of the surface `a³ + b³ + c³ − 3abc = 1`. See [ideas](ideas.md).

11. **Faster storage.** Can thirds addition be done in fewer instructions than the current mask version, e.g. with a single carry trick? And is there a layout where the arms automorphisms are all one instruction?

12. **The rotating Collatz map.** Are `+1 → |2 → |1 → −2 → −1 → +4 → +2` and the 31-step cycle through `+41` the only cycles? See [collatz](fun/collatz.md).

13. **Mirror-breaking multiplications.** For each of the 8 associative tables with + as 1 that break the |/− mirror, what's the best "partial distributivity" you can get? Is there a natural multivalued product that distributes *and* breaks the mirror?

If you solve one, open a PR or just tell me.
