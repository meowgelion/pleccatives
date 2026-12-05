# pleccative

What happens if numbers get a third sign?

Besides `+` and `−` there's `|`, read "pleccative" ("plec" for short). So `|3` is plec three. A number has exactly one sign, and `−|3` doesn't mean anything, same as `−+3` doesn't. Picture three rays glued together at a single zero:

```
            |
            |
            |
            0 ------- +
           /
          /
         −
```

This repo is me (with a lot of help) trying to pin down what actually works with these. It sits next to the big compendium doc, *Pleccative Numbers: Theories, Axioms and Open Problems*, and it's for fun, but I want the math to be right. So the main claims are proved in Lean 4 (no `sorry`, no extra axioms) and double-checked by brute force in Python.

## the rules

1. Same sign: add the sizes and keep the sign. `|1 + |2 = |3`, just like `−1 + −2 = −3`.
2. Different signs: the bigger size wins by the difference, and a tie is 0. `|5 + 4 = |1`, `|4 + 5 = 1`, `|4 + (−4) = 0`.

One way to think about it: a pleccative is contrarian. Up against a positive it acts negative, and up against a negative it acts positive.

Rule 2 doesn't care which signs are involved, so all three signs are on equal footing. Nothing in the rules makes `+` special. (That symmetry ends up mattering a lot, see subtraction below.)

The catch is that addition stops being associative once all three signs show up:

```
(|5 + 4) + (−4)  = |1 + (−4) = −3
(4 + (−4)) + |5  = 0 + |5    = |5
(|5 + (−4)) + 4  = |1 + 4    = 3
```

Same three numbers, three different answers.

## so does addition work or not?

Short answer: it works perfectly on any two of the three rays, and once all three show up it **can't** be fixed while staying a normal binary operation. That's a theorem, and its proof is one line:

> In anything associative with a zero, a number can only have one opposite. Here `+1` has two, `−1` and `|1`.

So something has to give. Each of these exits works, and each gets its own page:

| what you give up | what you get | where |
|---|---|---|
| associativity | the Arms (the rules above). Brackets matter only in a very specific case | [docs/01-the-arms.md](docs/01-the-arms.md) |
| "one answer" | **hyperaddition**: the sum is the *set* of everything the pile could cancel down to. It never depends on brackets | [docs/03-hyperaddition.md](docs/03-hyperaddition.md) |
| two-way cancelling | the Plane: you need `+1 + (−1) + |1` to get 0. Associative, and it's the complex numbers in disguise | [docs/06-the-plane.md](docs/06-the-plane.md) |
| binary-ness | a **combination** rule that looks at all the numbers at once. There's exactly one fair one (Balance) | [docs/03-hyperaddition.md](docs/03-hyperaddition.md#combination-the-single-valued-version) |

## the main results

These are the things I think are actually new, or at least aren't in the compendium.

**Exactly when brackets matter.** `(x + y) + z ≠ x + (y + z)` happens exactly when x, y, z sit on three different rays *and* the middle one is smaller than the other two put together. In every other case, brackets don't matter. Any two rays together are literally just the integer/real number line. With random signs and uniform random sizes, brackets matter 5/27 of the time. → [docs/01-the-arms.md](docs/01-the-arms.md)

**Hyperaddition is a ball.** Dump all your numbers on a pile and keep a total for each sign: P, N, Q. The set of numbers the pile can cancel down to is the ball of radius `min(P, N, Q)` centered at the Balance answer, measured along the rays. The pile can vanish completely exactly when P, N, Q are the side lengths of a triangle. Every way of bracketing your numbers lands inside this ball, and if you're allowed to break numbers into pieces first, the bracketings fill the whole ball. → [docs/03-hyperaddition.md](docs/03-hyperaddition.md)

![hypersum balls](figures/hypersum_balls.svg)

**The only thing you can count is parity.** Any map from the integer Arms into any associative structure that respects addition only sees whether the size is even or odd. Over the reals, even that bit disappears. → [docs/02-why-addition-breaks.md](docs/02-why-addition-breaks.md)

**The compendium's three-input rules are all picks from the same ball.** Tug is the near edge of the ball, Coalition is the far tip on the middle ray, and Balance is the center. On the integers there's a twist: Balance is only actually reachable when the smallest total is even.

**The quadratic dynamics threshold checks out.** The compendium reports that `z → z² + c` stays bounded for `c = −r` (or `|r`) up to `r = √(9+6√3)/4 ≈ 1.1009` and flags it as needing independent verification. I re-derived it from scratch: it's the positive root of `256r⁴ − 288r² − 27`, from a tangency (double-root) condition. → [docs/07-checking-the-compendium.md](docs/07-checking-the-compendium.md)

## three open questions

**A) Subtraction.** Define `x − y` as "the thing you add to y to get x". Then:

- `|2 − |1 = |1`. Nothing else works, so `|3` is out.
- `|1 − |2 = ±1`, and I mean that literally. Both `+1` and `−1` work, nothing else does, and there's a proof that no single-valued subtraction can choose between them without favoring + over −.

The general rule is short and is written out in [docs/04-subtraction-and-multiplication.md](docs/04-subtraction-and-multiplication.md).

**B) Combination.** A binary associative version is impossible (see above). There is a bracket-free one, though: **Balance**. Take the totals, subtract the smallest from all three, then add what's left. It's the only rule that (1) only looks at the totals, (2) treats `+t, −t, |t` together as nothing, and (3) agrees with normal addition when a sign is missing. That's proved too. The multi-valued version is hyperaddition. For the example `|5, 4, −4` the hypersum is `{|5, |3, |1, ±1, ±3}`. All three bracket answers are in there, and Balance says `|1`, right in the middle.

**C) Multiplication.** If you want to be able to divide (the signs form a group), then `(−)(−) = +` has to go. Three is odd and a "minus" wants to pair off. The nicest option is cyclic: `(−)(−) = |`, `(|)(|) = −`, `(−)(|) = +`. It keeps positive × positive exactly as normal and it distributes over the Arms addition for free. The other option keeps all ordinary multiplication but breaks distributivity. Details and tradeoffs → [docs/04-subtraction-and-multiplication.md](docs/04-subtraction-and-multiplication.md)

## what's where

```
lean/                   Lean 4 proofs, core Lean only (no Mathlib, builds in under a minute)
  Pleccative/Basic.lean           the Arms, examples, commutativity
  Pleccative/Normal.lean          normal form `of s n` + the one lemma everything uses
  Pleccative/Assoc.lean           exactly when brackets matter; two rays = ℤ
  Pleccative/NoGo.lean            why no associative addition; the minus sign collapses
  Pleccative/Parity.lean          the only invariant is parity
  Pleccative/Hyper.lean           hyperaddition: triangles, soundness, completeness, the ball
  Pleccative/Symmetry.lean        relabelling rays, scaling, cyclic multiplication distributes
  Pleccative/SignHypergroup.lean  the sign shadow is an honest (associative) hypergroup
  Pleccative/Plane.lean           Eisenstein integers, polysign, piles → plane
  Pleccative/Questions.lean       subtraction, Balance is unique, no group with (−)(−)=+
scripts/
  arms.py           reference implementation to play with
  check_all.py      brute-force/numeric checks of every claim in the docs
  bracket_game.py   how often bracketings cover the whole hypersum
  make_figures.py   draws figures/hypersum_balls.svg
docs/               the write-ups
```

## running it

Lean (you need [elan](https://github.com/leanprover/elan)):

```
cd lean
lake build
```

The toolchain is pinned in `lean/lean-toolchain` (Lean 4.24.0). No Mathlib, so there's no giant download.

Python (standard library only; `sympy` and `mpmath` are optional):

```
cd scripts
python3 check_all.py
python3 bracket_game.py 5
```

## honesty section

- **Lean proofs are about integer sizes.** I did that on purpose so it builds with plain Lean and `omega` can do the arithmetic. The real-number versions use the same algebra with the parity conditions dropped. Those proofs are written out in the docs, but they're on paper only.
- **Checked numerically, not proved in Lean:** the 5/27 probability, the dynamics threshold (derived on paper, with sympy for the algebra), the closed form for 3-element bracketings, and the bracket-game table.
- **Not mine:** unique inverses in monoids is textbook stuff. The Plane is Tim Golden's polysign P3, which is ℂ. The two-sign part of the sign shadow is the standard sign hyperfield, and the triangle condition is basically Viro's triangle hyperfield showing up in a new place. I haven't done a real literature search on the hypersum ball, so if you've seen it somewhere, tell me.
- **Couldn't reproduce:** the compendium cites "147 failures out of 484 ordered pairs" from another source, and I couldn't work out what was being counted. More in [docs/07-checking-the-compendium.md](docs/07-checking-the-compendium.md).

## related reading

- Oleg Viro, *Hyperfields for Tropical Geometry I* (arXiv:1006.3034). The triangle hyperfield is in §5.
- Jaehwan Kim, *Three-sign cancellation hypernumber systems and associator curvature* (arXiv:2602.21207). Also a third sign with hyperaddition, but a different design: there the third sign records cancellation.
- Aliaga-Rojas, Landero-Sepúlveda, Inostroza-Ponta, *Multisign Algebra* (arXiv:2512.05421).
- Tim Golden's polysign numbers (sci.math threads, bandtech.com).

Open questions I'd like to see answered are in [docs/open-questions.md](docs/open-questions.md).
