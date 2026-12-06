# exponents and roots

lean: [`exponents.lean`](../../tests/lean/pleccative/exponents.lean), [`parity.lean`](../../tests/lean/pleccative/parity.lean), [`circulant.lean`](../../tests/lean/pleccative/circulant.lean), [`powers.lean`](../../tests/lean_mathlib/pleccative_real/powers.lean) (mathlib) · checks: `python/check_powers.py`, `python/check_matrices.py`, `tests/gap/powers.g`, `tests/pari/powers.gp`, `c/powers_check.c`

everything here uses the cyclic product from [subtraction_and_multiplication](subtraction_and_multiplication.md): sizes multiply, and signs add as thirds of a turn (`+` is 0, `|` is 1, `−` is 2). reciprocals and fractions have their own page, [reciprocals_and_fractions](reciprocals_and_fractions.md).

## the short version

| exponent | pleccative base `s·a` | how many answers |
|---|---|---|
| whole number `n` | `sⁿ·aⁿ`, the sign going `+, s, s², +, …` | one |
| negative whole number `−n` | `1/(s·a)ⁿ` | one (base ≠ 0) |
| `1/n`, 3 ∤ n | one n-th root | one |
| `1/n`, 3 \| n | three roots (one per ray) if the base is positive, none otherwise | three or none |
| `p/q`, 3 ∤ q | sign `s^(p·q)`, size `a^(p/q)` | one |
| `p/q`, 3 \| q (in lowest terms) | only for positive bases | one, on `+` (or three, if you allow every root) |
| any real `r` | only for positive bases: `+a^r` | one |
| a pleccative | no exponent law survives (way 1 below) | – |

## whole powers

`(s·a)ⁿ = sⁿ·aⁿ` (`pow_of`). the sign goes round every three steps, so

```
(|2)¹ = |2     (|2)² = −4     (|2)³ = +8     (|2)⁴ = |16 …
(−2)¹ = −2     (−2)² = |4     (−2)³ = +8     (−2)⁴ = −16 …
```

every cube is positive. that one fact explains nearly everything else on this page.

negative powers are reciprocals of positive ones: `x^(−n) = 1/xⁿ`, and `x^(m+n) = x^m · x^n` for all whole `m, n`, negative included (checked in `check_powers.py`; it follows from `mul_assoc'` and `recip_mul` in lean). `(|2)^(−1) = −½`.

## roots and radicals

the n-th power map on signs sends `s` to `sⁿ`. if 3 doesn't divide `n`, that map just permutes the three signs, so it can be undone. if 3 divides `n`, it sends every sign to `+`. so:

**theorem** (`root_unique`, `root_exists`). if 3 ∤ n, every number has exactly one n-th root.

**theorem** (`roots_three`, `no_root_off_pos`). if 3 | n, a positive number `+b` has exactly three n-th roots, `+b^(1/n)`, `|b^(1/n)` and `−b^(1/n)`. a nonzero number on `|` or `−` has none.

the sign of the root when 3 ∤ n: it's `s` itself if `n ≡ 1 (mod 3)`, and `s²` (the mirror sign) if `n ≡ 2 (mod 3)`. some examples:

```
√(−4) = |2          √(|4) = −2          √(+4) = +2          (one each)
∛8 = +2, |2, −2     ∛(|8): none         ∛(−8): none
⁴√(−16) = −2        ⁵√(|32) = −2        ⁶√64 = +2, |2, −2
```

so square roots never need imaginary numbers, and never come in ± pairs either: `−2` is not a square root of `+4`, because `(−2)² = |4`. that's the trade the cyclic product makes. the "plus or minus" ambiguity of ordinary square roots moves to cube roots, where it becomes a choice of three.

radicals simplify the way you'd hope as long as the root index isn't a multiple of 3: `√(|8) = −2·√2` because `√(|1) = −1`. with the cube root, `∛(+16) = 2·∛2` on each of the three rays, and `∛(|16)` doesn't exist.

gap and pari/gp check the root counts a different way: they embed the cyclic product in the number field ℚ(ω), `ω² + ω + 1 = 0`, by `s·a ↦ a·ωᵏ`, factor `xⁿ − y` there with their own code, and count the roots that land on a ray. `x² = −4` has two roots in ℚ(ω), `2ω` and `−2ω`, and only `2ω = |2` is on a ray.

## rational and real exponents

**theorem** (`no_rational_powers`). there's no way to give `|1` a power for every rational exponent so that `|^(r + q) = |^r · |^q` and `|^1 = |1`.

the proof is one line. `|^(1/3)` cubed would have to be `|1`, but every cube is `+`.

what does work is the exponents whose denominator isn't a multiple of 3. for those, `s^(p/q)` is the q-th root of `s^p`, which exists and is unique, and its sign is `s^(p·q)`, because `q² ≡ 1 (mod 3)` whenever 3 ∤ q (`rational_power_sign`). the exponent law holds on all of them. in algebra terms: the signs form the group ℤ/3, the exponents that act on it are the rationals with denominator prime to 3, and they act through `p/q ↦ p·q mod 3`.

so the arms behave like the negative reals here. `(−8)^(1/3) = −2` is fine for an ordinary negative number, but `(−8)^(1/2)` isn't, and `(−8)^π` has no sensible value. for pleccatives the bad denominators are the multiples of 3 instead of 2, and real exponents only make sense on the positive ray: `(+a)^r = +a^r`.

## pleccative exponents

"2 to a pleccative power" can mean three different things. they give different answers, so it's worth keeping them apart.

### way 1: exponent laws with pleccative addition in the exponent

you want `2^(x + y) = 2^x · 2^y`, where `x + y` is pleccative addition.

- `+n` cancels `−n`, so `2^(−n) = 1/2ⁿ`.
- `+n` also cancels `|n`, so `2^(|n) = 1/2ⁿ`. **pleccative exponents give the same output as negative ones.**
- but `|n` and `−n` also cancel each other, so `2^(|n) · 2^(−n) = 1`, i.e. `(1/2ⁿ)² = 1`. contradiction, unless everything is 1.

**theorem** (`exp_collapse`, in any associative setting at all): `e(|n) = e(−n) = e(+n)` and `e(+n)² = 1`. on the reals that makes every such exponential constant. on the integers only even/odd survives (`envelope`). so way 1 is a dead end. the observation `2^(|n) = 1/2ⁿ` is literally the first line of the proof that it collapses.

### way 2: the sign tells you which multiplication to repeat

`b^(s·n)` = "multiply by `b` n times", with the sign choosing what "un-multiplying" means. in the cyclic world:

- `|` and `−` are mirror twins (see [multiplication_tables](multiplication_tables.md)), so whatever rule you pick, `b^(|n)` and `b^(−n)` come out as mirror images: different numbers, swapped roles.
- to get them genuinely unrelated you need a table that breaks the mirror. that means giving up distributivity or giving up the 1 (same page).

### way 3: the matrix / pile world

`2^x = exp(ln 2 · x)` with `x` a pile ([matrices](matrices.md)):

```
2^(|1) = 1.05566 + 0.70278 p + 0.24156 p²
2^(−1) = 1.05566 + 0.24156 p + 0.70278 p²      (−1 is p² here)
```

different, mirror images (the last two coefficients swap), and **neither is 1/2**. that's because `p²` is "pleccative negative", not ordinary negative: `(p²)² = p`, not 1. ordinary `1/2` is `2^(−1·i)` with a real minus sign, which is a different object. exponent laws hold here because matrix addition is pile addition, not pleccative addition.

## logs

this is where something imaginary-like really shows up. in the matrix world, `|1 = exp((2π/3√3)(p − p²))`, so

```
log(|1) = (2π/3√3)(p − p²) ≈ 1.2092 (p − p²)
log(−1) = (2π/3√3)(p² − p)                       (mirror)
```

each one is only defined up to adding a whole multiple of `(2π/√3)(p − p²)`, the same way `log(i)` is only defined up to `2πi`. in the plane picture these are exactly `±2πi/3`, the angles of `ω` and `ω²`.

on the arms themselves there's no useful log of `|1`. a real-valued log that turns products into sums would need `3·log(|1) = log(+1) = 0`, so it can't tell `|1` from `+1`. it's the same "every cube is positive" fact again.
