# open questions

Things I'd like to know, roughly in order of how much I want to know them.

1. **Bracket game for n ≥ 4.** Exactly which hypersum points can you hit by bracketing the numbers you were given, without splitting them? See [05](05-bracket-game.md). Three numbers is solved.

2. **Real-number Lean.** Port the main theorems to real sizes (probably with Mathlib, over any linearly ordered field). The algebra is identical, minus the parity conditions, so this is mostly plumbing. The ball theorem over ℝ would be nice to have formally.

3. **Hypersum of hypersums.** Hyperaddition is genuinely n-ary. Is there a nice algebraic structure that captures "piles plus evaluation" (something like a monoid with a multivalued valuation to the tripod) where the ball theorem is a standard result in disguise?

4. **Probability.** If you pick a random bracketing of a random list, where in the ball do you land? The compendium asks about "last-word probabilities". It seems like the answer should concentrate near the edges, since bracketings like the edges (see the three-number case).

5. **Calculus on the Arms** (the compendium's Q001–Q005). With hyperaddition, maybe a set-valued integral is natural. A Riemann sum of an Arms-valued function would be a hypersum, i.e. a ball. Does the radius go to 0 when the function is continuous and doesn't cross 0? (Feels like yes.)

6. **Subtraction as a set.** `x − y` has one or two answers. What's the nicest algebraic description of `(Arms, +, −)` with set-valued minus? It looks a lot like the hyperstructure literature's "reversibility" axiom, except with two reverses.

7. **Other sizes.** With sizes in an ordered group `A`, the associative shadow should be `A/2A`. Is there a version of the ball theorem with sizes in ℤ² or something weirder?

If you solve one, open a PR or just tell me.
