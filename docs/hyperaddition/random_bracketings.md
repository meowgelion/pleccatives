# where random bracketings land

lean: [`bracketings.lean`](../../tests/lean_mathlib/pleccative_real/bracketings.lean) · checks: `python/check_research.py`, `tests/gap/research.g`, `tests/pari/research.gp`, `c/research_check.c`

the hypersum of a pile is a ball (radius = smallest total, center = Balance), and every bracketing lands somewhere in it. open question 4 asked where. i guessed "near the edge". that's wrong once there are more than a handful of numbers.

## three numbers: always on the edge

three numbers on three different rays: **both bracketings, in every order, land exactly on the sphere**. the distance to Balance is exactly the radius. so for n = 3 nothing lands strictly inside. you get the center if a ray is missing (radius 0), otherwise the sphere. (`three_on_sphere`, proved for all real sizes.)

example: `+5, −4, |10`. the totals put the center at `|5` with radius 4. `(+5 ⊙ −4) ⊙ |10 = |9` and `+5 ⊙ (−4 ⊙ |10) = |1` are both at distance 4.

## many numbers: near 0, not near the edge

take n random numbers (random ray, random size) and bracket them at random. the ball's radius grows like n/3 and its center drifts like √n. the answer itself stays small:

| how you bracket | size of the answer as n grows |
|---|---|
| left to right (`((x₁ ⊙ x₂) ⊙ x₃) ⊙ …`) | **doesn't grow**: settles to a fixed distribution |
| uniformly random bracketing | grows very slowly (2.3, 4.3, 6.1, 7.3 for n = 10, 100, 1000, 10 000) |
| merge two random pieces at a time | grows roughly like n^0.3 |

so relative to the ball, every answer ends up near the **center**, and the distance shrinks like 1/√n. but that's only because 0 is near the center compared to the radius. the answers cluster around **0**, and the center wanders off.

## the left fold has a stationary law

fold left to right, with sizes Exp(1) and rays uniform. on its own ray the running total gets pushed out by one sign in three and pulled in by the other two, so it drifts back toward 0 and settles:

> **the running total's size converges to Exp(1/3)**: mean 3, whatever n is.

with k signs instead of three it's **Exp((k − 2)/k)**. for k = 2, ordinary ±, that's rate 0: the ordinary random walk, which never settles and grows like √n. three is the first number of signs where adding up random things stays bounded.

why it works: if a ~ Exp(λ) and E ~ Exp(1), then a + E has density `λ/(1−λ)·(e^(−λx) − e^(−x))` and |a − E| has density `λ/(1+λ)·(e^(−λx) + e^(−x))`. mix them 1/k and (k−1)/k. the e^(−x) parts cancel and the e^(−λx) parts add back up to λ exactly when λ = (k − 2)/k. lean checks that algebra (`stationary_rate`). sympy does the integrals symbolically, pari to 58 digits, and python and c simulate it (c: 200 000 runs each for k = 3, 4, 5, KS distance ≈ 0.001).

## what's still open

- the growth law for uniformly random bracketings looks logarithmic, or slower. not proved.
- the merge exponent (≈ 0.3) isn't pinned down.
- the fold's law for other size distributions. uniform sizes on [0, 1] settle too (mean ≈ 0.99 in simulation), but i don't have a formula for that limit.
