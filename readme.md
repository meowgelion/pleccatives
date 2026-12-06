# pleccative

what happens if numbers get a third sign?

besides `+` and `−` there's `|`, read "pleccative" ("plec" for short). `|3` is plec three. picture three rays glued together at one zero:

```
            |
            |
            0 ------- +
           /
          −
```

same sign: add the sizes (`|1 + |2 = |3`). different signs: the bigger size wins by the difference, and a tie is 0 (`|5 + 4 = |1`, `|4 + (−4) = 0`). so a pleccative acts negative against positives and positive against negatives. but once all three signs show up, brackets matter:

```
(|5 + 4) + (−4)  = −3        (4 + (−4)) + |5  = |5
```

this repo works out what actually holds. it sits next to the compendium doc (*pleccative numbers: theories, axioms and open problems*). it's for fun, but every claim is proved in lean 4 or labelled as checked.

## the short version

- **addition breaks in exactly one situation:** all three rays show up and the middle size is smaller than the outer two combined. that's the whole story, proved. and no associative fix exists: in anything associative, a number has one opposite, and `+1` has two (`−1` and `|1`).
- **stop choosing brackets and you get a ball.** put everything on a pile. the answers every bracketing can give form a ball of radius = the smallest of the three totals, around one fair center called Balance. → [hyperaddition](docs/hyperaddition/hyperaddition.md)
- **one axiom list, and a catch.** a *pleccative hyperfield* is a hyperfield with a turn `w`, `w³ = 1`. in every one of them **+1 never cancels |1**, so one of +1's two opposites has to go: either minus becomes plus, or you get six signs instead of three. three examples are proved (K, V, F₄). → [real_sizes_and_the_axiom_list](docs/algebra/real_sizes_and_the_axiom_list.md)
- **or keep both opposites.** *tropical pleccatives* (bigger size wins, ties go fuzzy) are associative for every real size, and there +1 cancels −1 *and* |1. what they give up is having one negative. → [hyperfields_and_tropical](docs/hyperfields/hyperfields_and_tropical.md)
- **dividing and roots work, with one catch.** with the cyclic product every nonzero number has one reciprocal (`1/|2 = −½`), fractions add the school way, and square roots need no imaginary numbers (`√(−4) = |2`). the catch is 3: every cube is positive, so cube roots come in threes or not at all, and `|1` has no `|^(1/3)`. → [reciprocals_and_fractions](docs/algebra/reciprocals_and_fractions.md), [exponents_and_roots](docs/algebra/exponents_and_roots.md)
- **also:** polynomial roots over K (newton polygon + the field with 4 elements), where random bracketings land (near 0, and three numbers always hit the edge of the ball), and calculus on the arms (a continuous function that never hits 0 has a single-valued integral). → [all_results](docs/all_results.md)
- **in a computer:** the "thirds" layout fits 8 to 128 bits with no waste and runs at about 1.2× plain integer addition. → [bits_and_bytes](docs/computing/bits_and_bytes.md)

![hypersum balls](figures/hypersum_balls.svg)

## where to start

1. [the_arms](docs/basics/the_arms.md) and [why_addition_breaks](docs/basics/why_addition_breaks.md): the rules and the one-line no-go
2. [hyperaddition](docs/hyperaddition/hyperaddition.md): the ball
3. [real_sizes_and_the_axiom_list](docs/algebra/real_sizes_and_the_axiom_list.md): the axiom list and its examples
4. [walkthrough.pdf](paper/walkthrough.pdf): everything from the axioms up, each result tagged with its lean proof

after that: [all_results](docs/all_results.md) (the full list), [open_questions](docs/open_questions.md), [variations](docs/variations.md) (every version of every operation), [compendium_models](docs/checks/compendium_models.md) (each of the compendium's provisional models, formalized and checked), [ideas](docs/ideas.md).

## how it's checked

proofs are in lean 4: whole-number sizes in [`tests/lean/`](tests/lean/) with no libraries, real sizes with mathlib in [`tests/lean_mathlib/`](tests/lean_mathlib/). no `sorry`, standard axioms only. separately written python, c, gap and pari/gp code checks the same statements again, by brute force, exact fractions, 60-digit reals or a different language's own algebra. each check was also run against a deliberately broken statement, to make sure it can fail. latex can't check math, but a script makes sure every lean name the papers cite exists.

layout, how to run everything, git (it's sha-256) and the honesty section: [guide](docs/guide.md).

## use it in code

[pleccative-rs](https://github.com/meowgelion/pleccative-rs) is a rust crate with all of this: the numbers, piles and the ball, fractions, powers and roots, the thirds bit encoding, the hyperfield axiom checker, model K with polynomial roots, and tropical pleccatives. it's tested against this repo's c library and python research code.

[pleccative-calculator](https://github.com/meowgelion/pleccative-calculator) is a desktop calculator built on it: exact fractions, set-valued answers (`|1 ⊖ |2 = ±1`, three cube roots), and a tab that shows what every bracketing gives.
