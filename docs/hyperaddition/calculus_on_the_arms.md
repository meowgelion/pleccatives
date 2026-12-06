# calculus on the arms

lean: [`calculus.lean`](../../tests/lean_mathlib/pleccative_real/calculus.lean) · checks: `python/check_research.py`, `tests/pari/research.gp`

the compendium asks (Q001–Q005) whether you can integrate an arms-valued function. with hyperaddition the answer is yes, and it's natural.

## the integral is a ball

an arms-valued function f on [a, b] is three functions g₊, g₋, g| ≥ 0, with at most one nonzero at each point (f(x) sits on one ray). it's continuous in the tripod's distance exactly when the three parts are.

a riemann sum puts every slice f(x)·dx on one pile. the totals are riemann sums of g₊, g₋, g|, and they converge to the three ray integrals. so the integral is the hypersum of that pile:

> **∫f is the ball of radius min(∫g₊, ∫g₋, ∫g|) around Balance of the three integrals.**

a set-valued integral, made of every answer some order of adding the slices could give.

## when is it one number?

- a hypersum is a single point exactly when one of the totals is 0 (`single_valued_iff`). so ∫f is single-valued iff f puts no mass on some ray.
- **if f is continuous and never 0 on [a, b], it stays on one ray** (`one_ray`). to switch rays it would have to pass through 0. so two of the three integrals vanish, the radius is 0, and ∫f is the ordinary integral along that ray (`radius_zero`).

that answers open question 5: yes. continuous and never crossing 0 means single-valued.

## the ordered integral

if you add the slices in the order they come (left to right), you get one point of the ball, the **ordered integral**. it behaves like a little ODE. the running total moves toward f(t)'s ray at speed |f(t)|. on the same ray it moves outward. on another ray it moves toward 0, and through it onto f's ray if f wins.

example: three humps, + on [0, ⅓], − on [⅓, ⅔], | on [⅔, 1], joined continuously through 0 (`sin(3πt)`, `sin`, `2·sin`). the ray integrals are 2/3π, 2/3π, 4/3π, so the ball has center |2/3π and radius 2/3π. the ordered integral: + and − cancel exactly, then | adds 4/3π. it lands at **|4/3π, on the sphere**, which is the three-numbers-on-three-rays result again.
