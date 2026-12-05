# ideas: math that plugs into this, and fun stuff to build

each idea is marked **[lean]** (proved), **[checked]** (numerically, `python/check_ideas.py` unless it says otherwise), **[known]** (standard math that already exists), or **[open]**.

## math

**1. order-3 trig functions.** in the matrix model ([matrices](algebra/matrices.md)), `exp(t·p) = a(t) + b(t)p + c(t)p²`. the three parts rotate under differentiation, `(a, b, c)' = (c, a, b)` **[checked]**, so each one solves `y''' = y`. they satisfy the cubic pythagoras identity `a³ + b³ + c³ − 3abc = 1`. the algebra behind that is **[lean]**: `det_eq`, `det_mul`. so `a` and `b` are to `y''' = y` what cos and sin are to `y'' = −y`. there's old literature on these ("generalized hyperbolic functions"). worth exploring: addition formulas, a pleccative "unit circle" `{det = 1}`, which is a surface in 3d.

**2. symmetrical components.** splitting a triple into (mass, plane point) is the discrete fourier transform for three things **[lean: `mass_mul`, `plane_mul`, `mass_plane_inj`]**. electrical engineers call it fortescue's symmetrical components and use it for three-phase power **[known]**. the plane norm `√(a² + b² + c² − ab − bc − ca)` is the neutral current of an unbalanced three-phase load with in-phase currents **[checked]**. a balanced load (`+t, −t, |t`) is three-way cancellation.

**3. the pleccative mandelbrot set.** iterating `z ↦ z² + c` on triples splits exactly: mass iterates the real map and plane iterates the complex one **[lean: `mass_iter`, `plane_iter`]**. so `c` stays bounded iff `mass(c)` is in `[−2, 1/4]` and `plane(c)` is in the usual mandelbrot set **[checked]**. it's a product of two classic fractals. the arms version, where pleccative addition snaps every step, is a different and much less understood beast. its threshold `√(9+6√3)/4` is in [checking_the_compendium](checks/checking_the_compendium.md).

**4. integer pleccatives you can divide by.** among integer triples, the only ones with inverses are the six signed units `±1, ±|1, ±(−1)` **[known: higman's theorem on group rings; checked for small entries]**. it's the same six units as the eisenstein integers. so factorization in this world is essentially eisenstein-integer factorization glued to ordinary integers.

**5. pleccative matroids [open].** matroids over tracts need a unique ε ([hyperfields_and_tropical](hyperfields/hyperfields_and_tropical.md)). the natural replacement condition: the three plücker products' sign totals form a triangle. does that give a sensible theory? does it relate to F₄-matroids, since characteristic 2 also has no signs?

**6. tropical geometry.** the arms is the tropical line **[lean]**. "tropical pleccatives" give an associative hyperaddition **[lean, sizes ≤ 3]**. next steps: tropical pleccative polynomials, and whether their "roots" (where the hypersum contains 0) give a nice hypersurface theory, the way the signed tropical hyperfield does for real tropical geometry **[open]**.

**7. random piles almost always vanish.** throw `n` random unit numbers on a pile, with `n` even. the chance the pile can cancel to exactly 0 is about 0.77 for `n = 10`, 0.999 for `n = 100`, and essentially 1 after that **[checked]**. the reason: the totals are all about `n/3`, which is a triangle with room to spare. meanwhile Balance is only about `√n` from zero and the ball radius is about `n/3`. so long pleccative sums are hugely uncertain unless you fix the bracketing. **[open]**: the exact limiting distribution of a random bracketing's answer inside the ball.

**8. a commutative non-associative "ring".** the arms with cyclic multiplication has commutative, non-associative addition, associative multiplication, and distributivity **[lean: `mul_comb`]**. most "non-associative rings" in the literature have non-associative *multiplication*. this is the rarer flavour. which identities does it satisfy? it's diassociative and power-associative **[lean]**. what's its variety of identities **[open]**?

**9. quasigroups and loops.** the possible sign multiplications that distribute are exactly the latin squares of order 3 **[lean: `dist_iff_latin`]**. so the general theory of quasigroups and loops is the natural home for "pleccative multiplication without a 1". with n signs, the distributive multiplications with a 1 are the loops of order n: 1, 1, 4, 56 for n = 2..5 **[checked]**. non-associative ones start at n = 5. there's a big existing literature to borrow from.

**10. collatz-type maps with a phase.** the "tripling turns the ray" map ([collatz](fun/collatz.md)) is a collatz problem on ℤ × ℤ/3. it fits conway's framework of generalized collatz functions, and conway showed that framework contains undecidable problems **[known]**. finding all its cycles is a nice computational project **[open]**.

**11. the polygon inequality.** with n signs, a pile can vanish iff the biggest total is at most the rest combined **[checked n ≤ 5]**. this is the same condition as "n sticks make a closed polygon", and it shows up in robotics (linkages) and in the moduli of polygons. random-polygon probability results transfer directly to "how likely is a random pile to vanish".

**12. galois-style symmetry.** the 6 relabellings of the signs act on everything (addition, the hypersum, the tropical line). the cyclic product only keeps the rotations, plus the |/− swap as an automorphism. asking "which constructions are symmetric under which subgroup of S₃" sorts every variation in [variations](variations.md).

## fun stuff to build

**a. three-way counters for distributed systems.** a "PN-counter" is a classic mergeable counter (one total for increments, one for decrements). a pile is the three-sign version: merging is adding totals, which is associative and commutative, so replicas can sync in any order. reading it gives Balance or the whole ball of possible outcomes. `plec_acc` in `c/plec.h` is already one.

**b. the bracket game.** hand players some pleccative numbers and a target, and they choose the brackets. the hypersum tells you which targets are possible after splitting, and [bracket_game](hyperaddition/bracket_game.md) tells you how often you need to split. difficulty knob: chunky equal-size pieces make it hard.

**c. three-faction tug of war.** a pile is three teams pulling. a stalemate is possible exactly when the team sizes are the sides of a triangle. who wins depends on who fights whom first (the bracketing), and the ball is every possible ending.

**d. rock-paper-scissors arithmetic.** the cyclic sign product is a rotation by thirds. `+` is "keep", `|` is "rotate", `−` is "rotate back". pleccative multiplication is a natural way to encode any 3-cycle game.

**e. color.** an rgb color modulo gray (adding the same amount to r, g, b) is exactly the plane **[checked]**. the hue hexagon in hsv/hsl is a picture of it, and hsv's chroma is `max − min`. "remove the gray" is three-way cancellation.

**f. a pleccative calculator.** `c/plec.h` already has every operation, overflow-safe, in five widths. a small web or terminal calculator on top of it would be a weekend thing. a good party trick: type `|1 − |2` and get two answers back.
