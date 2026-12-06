# exponents and roots

lean: [`exponents.lean`](../../tests/lean/pleccative/exponents.lean), [`parity.lean`](../../tests/lean/pleccative/parity.lean), [`circulant.lean`](../../tests/lean/pleccative/circulant.lean) · checks: `python/check_matrices.py`

"2 to a pleccative power" can mean three different things. they give different answers, so it's worth keeping them apart.

## way 1: exponent laws with pleccative addition in the exponent

you want `2^(x + y) = 2^x · 2^y`, where `x + y` is pleccative addition.

- `+n` cancels `−n`, so `2^(−n) = 1/2ⁿ`.
- `+n` also cancels `|n`, so `2^(|n) = 1/2ⁿ`. **pleccative exponents give the same output as negative ones.**
- but `|n` and `−n` also cancel each other, so `2^(|n) · 2^(−n) = 1`, i.e. `(1/2ⁿ)² = 1`. contradiction, unless everything is 1.

**theorem** (`exp_collapse`, in any associative setting at all): `e(|n) = e(−n) = e(+n)` and `e(+n)² = 1`. on the reals that makes every such exponential constant. on the integers only even/odd survives (`envelope`). so way 1 is a dead end. the observation `2^(|n) = 1/2ⁿ` is literally the first line of the proof that it collapses.

## way 2: the sign tells you which multiplication to repeat

`b^(s·n)` = "multiply by `b` n times", with the sign choosing what "un-multiplying" means. in the cyclic world:

- `|` and `−` are mirror twins (see [multiplication_tables](multiplication_tables.md)), so whatever rule you pick, `b^(|n)` and `b^(−n)` come out as mirror images: different numbers, swapped roles.
- to get them genuinely unrelated you need a table that breaks the mirror. that means giving up distributivity or giving up the 1 (same page).

## way 3: the matrix / pile world

`2^x = exp(ln 2 · x)` with `x` a pile ([matrices](matrices.md)):

```
2^(|1) = 1.05566 + 0.70278 p + 0.24156 p²
2^(−1) = 1.05566 + 0.24156 p + 0.70278 p²      (−1 is p² here)
```

different, mirror images (the last two coefficients swap), and **neither is 1/2**. that's because `p²` is "pleccative negative", not ordinary negative: `(p²)² = p`, not 1. ordinary `1/2` is `2^(−1·i)` with a real minus sign, which is a different object. exponent laws hold here because matrix addition is pile addition, not pleccative addition.

## roots

with the cyclic product you don't need imaginary numbers for square roots:

- `√(−1) = |1`, `√(|1) = −1`, `√(+1) = +1`. each one is the *only* square root (`square_root`). squaring just permutes the signs.
- `+1` has exactly three cube roots: `+1`, `|1`, `−1` (`cube_roots`).

so "roots give special imaginary numbers" depends on the world. in the arms with the cyclic product, roots are plain pleccatives. in the plane, `|` sits at `ω` and `−` at `ω²`, and those *are* complex numbers.

## logs

this is where something imaginary-like really shows up. in the matrix world, `|1 = exp((2π/3√3)(p − p²))`, so

```
log(|1) = (2π/3√3)(p − p²) ≈ 1.2092 (p − p²)
log(−1) = (2π/3√3)(p² − p)                       (mirror)
```

each one is only defined up to adding a whole multiple of `(2π/√3)(p − p²)`, the same way `log(i)` is only defined up to `2πi`. in the plane picture these are exactly `±2πi/3`, the angles of `ω` and `ω²`.
