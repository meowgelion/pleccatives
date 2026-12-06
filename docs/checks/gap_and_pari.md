# cross-checks with gap and pari/gp

these are two free computer algebra systems, the open-source counterparts of magma. they re-derive results from the rest of the repo with completely separate code. this isn't a replacement for the lean proofs. it's a second opinion from tools built by other people, for exactly this kind of math.

## gap: [`tests/gap/checks.g`](../../tests/gap/checks.g)

```
gap -q tests/gap/checks.g          # about 7 seconds
```

| check | matches |
|---|---|
| all 19 683 sign tables; distributive (brute-force tested on actual pleccative numbers) = the 12 latin squares | `dist_iff_latin` |
| with + as 1, the only distributive table is cyclic | `cyclic_unique` |
| 81 tables with a 1: 11 associative, 8 of those break the \|/− mirror | `counts` |
| 12 distributive tables: 3 associative (three labellings of ℤ/3), 4 keep the mirror | `python/variations.py` |
| automorphisms of the cyclic table = {identity, \|/− swap}; it's the group C3 | [multiplication_tables](../algebra/multiplication_tables.md) |
| loops with a fixed identity, n = 2..5: 1, 1, 4, 56 | `python/n_signs.py` (only checked in python before) |
| LOOPS package: those are 2 (n = 4) and 6 (n = 5) loops up to isomorphism, 5 of the 6 non-associative | new |
| group ring ℚ[C3]: p³ = 1, (1 + p + p²)(1 − p) = 0 | `circulant.lean` |
| all 6 relabellings are symmetries of pleccative addition | `map_comb` |
| associator theorem, sizes ≤ 4 | `assoc_iff` |

and [`tests/gap/five_signs.g`](../../tests/gap/five_signs.g) goes through all 56 five-sign multiplications. it finds 6 classes and works out what each one satisfies (table in [n_signs_and_orders](../generalizations/n_signs_and_orders.md)): only the cyclic one is commutative, and one non-associative class still has well-defined powers.

and [`tests/gap/models.g`](../../tests/gap/models.g) redoes the [compendium model audit](compendium_models.md) and its fixes (K, V, the multivalued product including all 823 543 completions, D, H, I, R, O, the spiral grid). about 2 minutes, almost all of it the big search.

## pari/gp: [`python/check_pari.py`](../../python/check_pari.py)

```
pip install cypari2 && python3 python/check_pari.py
```

| check | matches |
|---|---|
| 7, 13, 19, 3 factor as claimed in ℤ[ω] | `plane.lean` |
| 7 splits, 3 ramifies, 2 stays prime in ℤ[ω] | new (the usual mod-3 pattern) |
| units of ℤ[ω] are exactly the 6 roots of unity | [ideas](../ideas.md) #4 |
| x³ − 1 = (x − 1)(x² + x + 1), i.e. the matrix ring splits as mass × plane | `mass_plane_inj` |
| a³+b³+c³−3abc = (a+b+c)(a²+b²+c²−ab−bc−ca) | `det_eq` |
| dynamics threshold: the resultant and pari's `algdep` both give 256r⁴ − 288r² − 27 | [checking_the_compendium](checking_the_compendium.md) |
| 2^ω, ω^ω, the matrix coefficients of 2^(\|1), and det = 1, to 50 digits | `python/check_matrices.py` |
| n signs fit b bits exactly ⟺ the order of 2 mod n divides b | now proved for 3, 5, 7, 15, 17 in `bit_widths.lean` |
| a prime is `a² − ab + b²` (the plane norm of a pile on two rays) ⟺ p = 3 or p ≡ 1 mod 3 | new |

and [`tests/pari/models.gp`](../../tests/pari/models.gp) is a plain gp script for the model audit: the spiral as actual complex numbers to 60 digits, model V on real laurent series, K's sign level as GF(4), H and I with rational sizes, D, R and O with irrational inputs.

```
gp -q tests/pari/models.gp                     # with the gp binary
cd pari && python3 run.py models.gp      # without it (cypari2)
```

the mathlib add-on has its own pair: [`tests/gap/real_addons.g`](../../tests/gap/real_addons.g) and [`tests/pari/real_addons.gp`](../../tests/pari/real_addons.gp) (see [real_sizes_and_the_axiom_list](../algebra/real_sizes_and_the_axiom_list.md)).

reciprocals, fractions, powers and roots are checked by [`tests/gap/powers.g`](../../tests/gap/powers.g) and [`tests/pari/powers.gp`](../../tests/pari/powers.gp). both send `s·a` to `a·ωᵏ` in the number field ℚ(ω), so products and inverses are the field's own, and roots come from factoring `xⁿ − y` there (gap's `RootsOfUPol`, pari's `nfroots`). see [exponents_and_roots](../algebra/exponents_and_roots.md).

### the bit-width rule, explained

`n` divides `2ᵇ − 1` exactly when 2 "comes back to 1" mod n within b steps. that's when the multiplicative order of 2 mod n divides b. the orders:

| n | 3 | 5 | 7 | 9 | 15 | 17 | 31 |
|---|---|---|---|---|---|---|---|
| order of 2 mod n | 2 | 4 | 3 | 6 | 4 | 8 | 5 |

so three signs fit every even width, five or fifteen fit every multiple of 4, seventeen fits every multiple of 8, and seven never fits a power-of-two width (its order is 3). two signs never fit at all, because 2 isn't even invertible mod 2.

## what about magma, latex, overleaf?

- **magma** is commercial, so it can't run here. gap and pari/gp cover what it would be used for in this repo.
- **latex / overleaf** only typesets. it doesn't check math. the paper in `paper/` is for reading, and every theorem in it points at the lean name that proves it.
