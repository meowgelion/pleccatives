# all results

the full list. the [readme](../readme.md) has the short version. paths below are relative to `docs/`.

- **exactly when brackets matter.** three different rays *and* middle size < outer sizes combined. the two answers land `2·min(a, b, c, a + c − b)` apart. with random signs and sizes it happens 5/27 of the time.
- **hyperaddition is a ball.** put everything on a pile with totals `P, N, Q`. the possible answers form a ball of radius `min(P, N, Q)` around the Balance answer. the pile can vanish exactly when `P, N, Q` are the sides of a triangle. every bracketing lands in the ball, and with splitting allowed, bracketings fill it.
- **the only thing you can count is parity.** any associative "shadow" of integer pleccative addition only sees even/odd. over the reals it sees nothing (proved with mathlib).
- **real sizes, proved.** everything above also holds with real sizes, minus the parity conditions: the ball is a whole ball and Balance is always reachable. → [real_sizes_and_the_axiom_list](algebra/real_sizes_and_the_axiom_list.md)
- **one axiom list.** a *pleccative hyperfield* is a hyperfield with a turn `w`, `w³ = 1`. in every one of them **+1 never cancels |1**, so "+1 has two cancellers" is exactly what has to go. it goes one of two ways: minus is plus (F₄, and K with real sizes, both proved to be examples) or six signs instead of three (V, also proved). → same doc, and [walkthrough.pdf](../paper/walkthrough.pdf) builds it all from the axioms up
- **tropical pleccatives keep both cancellers.** bigger size wins, a tie across rays gives either one or anything smaller. proved associative for every real size, with a closed form for any list. +1 cancels −1 *and* |1. the price is unique negatives, so it's not a hyperfield, and no pleccative hyperfield could have this addition. → [hyperfields_and_tropical](hyperfields/hyperfields_and_tropical.md)
- **polynomials over K.** a is a root exactly when the biggest terms' signs cancel in F₄. root sizes come from the newton polygon, root signs from an initial form over F₄. x³ + 1 has the three size-1 numbers as roots. multiplicities match gunn's theorem on all 761 roots tested. → [polynomials_over_k](algebra/polynomials_over_k.md)
- **random bracketings land near 0.** three numbers on three rays always land exactly on the sphere. with many numbers the answer stays small while the ball grows, so it ends up near the center. folding left to right, the running total settles to Exp(1/3) (Exp((k−2)/k) with k signs). two signs is the only case that never settles. → [random_bracketings](hyperaddition/random_bracketings.md)
- **calculus.** the integral of an arms-valued function is a ball of radius min of the three ray integrals. a continuous function that never hits 0 stays on one ray, so its integral is one number. → [calculus_on_the_arms](hyperaddition/calculus_on_the_arms.md)
- **the arms is the tropical line.** it's literally the tropical line from tropical geometry. sizes forget into viro's triangle hyperfield. baker–bowler tracts fail on exactly one axiom: the unique negative.
- **subtraction:** `|2 − |1 = |1` and `|1 − |2 = ±1` (both, provably no fair way to pick one).
- **multiplication:** a sign table distributes over pleccative addition exactly when it's a latin square. with + as 1, **cyclic is the only one** (`(−)(−) = |`), and it makes | and − mirror twins. to make them genuinely different you have to drop the 1 or drop distributivity. all 19 683 tables classified. → [multiplication_tables](algebra/multiplication_tables.md)
- **exponents and roots:** exponent laws force `2^(|n) = 2^(−n)` and then collapse to 1. in the cyclic world `√(−1) = |1`, and +1 has three cube roots. → [exponents_and_roots](algebra/exponents_and_roots.md)
- **collatz:** the obvious pleccative collatz is two copies of the ordinary one (proved). the "tripling turns the ray" version is new, with cycles of length 7 and 31 (no others up to 10⁶ on any ray). all its variants are relabellings of it (proved). → [collatz](fun/collatz.md)
- **n signs:** same associator theorem, the polygon inequality instead of the triangle one. three is the last case where the multiplication is forced. for five signs there are 6 multiplications, and the only commutative one is the cyclic group. **n signs fit b bits exactly iff the order of 2 mod n divides b** (proved for 3, 5, 7, 15, 17), so two signs never fit (that's why two's complement is lopsided) and three always do. → [n_signs_and_orders](generalizations/n_signs_and_orders.md)
- **matrices:** `2^(|1) = 1.05566 + 0.70278·p + 0.24156·p²` is correct, and it satisfies `a³+b³+c³−3abc = 1`. but matrix addition is pile addition, and no matrices can do pleccative addition. → [matrices](algebra/matrices.md)
- **the compendium's dynamics threshold `√(9+6√3)/4` is right.** it's the root of `256r⁴ − 288r² − 27`. → [checking_the_compendium](checks/checking_the_compendium.md)

![hypersum balls](../figures/hypersum_balls.svg)

## storing pleccatives in bits

no bit layout lets a normal (associative) adder do pleccative addition. that's a theorem, so every encoding has to compare sizes. the best layout i found is **thirds**: in n bits, `0`, then `+1..+M`, `|1..|M`, `−1..−M` with `M = (2ⁿ−1)/3 = 0x55…55`. it fits 8/16/32/64/128 bits with zero waste, because 3 divides 2ⁿ − 1 for even n. the add/mul/rotate/divide algorithms are proved correct in lean, and the c library is tested exhaustively at 8 and 16 bits. thirds runs at about **1.2× plain integer addition**. the separate-flag idea runs at 2.2× to 18×. → [bits_and_bytes](computing/bits_and_bytes.md)

**every version of every operation, side by side: [variations](variations.md).**

**the compendium's provisional models (R, S, O, H, D, K, V, I, the multivalued product, orderings, L, spiral), each formalized and checked: [compendium_models](checks/compendium_models.md).** short version: R, O, K, V and H's addition hold up. D, I, the multivalued product and H's multiplication are fixed (with proofs of exactly what each fix costs). the spiral is now defined. what can't be fixed is proved: a distributive multiplication for H, and S's laws under any completion.

