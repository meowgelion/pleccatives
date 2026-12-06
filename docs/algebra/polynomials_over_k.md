# polynomials over K

lean: [`poly_k.lean`](../../tests/lean_mathlib/pleccative_real/poly_k.lean) · checks: `python/check_poly_k.py`, `tests/pari/poly_k.gp`, `tests/gap/poly_k.g`

K is the pleccative hyperfield from [real_sizes_and_the_axiom_list](real_sizes_and_the_axiom_list.md): bigger size wins, equal sizes on different rays give the third ray, equal sizes on the same ray give anything smaller. signs multiply cyclically, sizes multiply. what do polynomials look like over it?

## a sum of many terms

the hypersum of any list in K (`ksum_iff`): take the biggest size M, and add up in F₄ the signs of the terms that reach M (F₄: s + s = 0, two different signs give the third).

- a sign s: the sum is exactly s·M
- 0: the sum is everything smaller than M

## roots

a is a root of `c₀ + c₁x + … + cₙxⁿ` when 0 is in the hypersum of the terms cᵢaⁱ. by the above (`root_iff`):

> **a is a root exactly when the biggest terms' signs cancel in F₄.**

that splits into two independent questions:

- **size**: the biggest term has to be reached at least twice. that's the tropical root condition, so root sizes are read off the newton polygon of the coefficient sizes.
- **sign**: at that size, the signs of a satisfy the **initial form**, the polynomial over F₄ made of just the top terms.

example (`cube_roots_of_one`): x³ + 1. in K, −1 = 1, so this is also x³ − 1. its roots are exactly the three numbers of size 1, **+1, |1 and −1**. over F₄, x³ + 1 = (x + 1)(x + w)(x + w²), so the three rays really are the three cube roots of 1.

## multiplicities

baker and lorscheid defined root multiplicities over any hyperfield: 0 if a isn't a root, otherwise 1 + the best multiplicity of a quotient q with p ∈ (x − a)·q. gunn proved that for a split tropical extension of a whole idyll, the multiplicity is the multiplicity of the root's sign in the initial form. K is the tropical extension of F₄ by the positive reals, so a root's multiplicity over K should be the multiplicity of its sign as a root of the initial form over F₄.

`check_poly_k.py` computes multiplicities straight from the baker–lorscheid definition, searching every quotient in K. it agrees with the F₄ prediction on all 761 roots of 854 random polynomials (129 of them multiple roots). pari (`ffgen(4)`, `valuation`) and gap (`GF(4)`, repeated division) recompute the F₄ side with their own polynomial code and agree too. a consequence: at each size, the multiplicities add up to at most the length of that newton polygon edge. over F₄ an initial form can be missing roots, so it can be less (x² + x + w has no roots in F₄ at all).

papers: baker–lorscheid, *descartes' rule of signs, newton polygons, and polynomials over hyperfields* (j. algebra 2021). gunn, *tropical extensions and baker–lorscheid multiplicities for idylls* (arXiv 2211.06480).
