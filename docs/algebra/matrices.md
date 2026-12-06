# matrices

lean: [`circulant.lean`](../../tests/lean/pleccative/circulant.lean) · checks: `python/check_matrices.py`

## the claim

> say we want 2^(|1). let p be the matrix that cycles the three signs, so i = +1, p = |1, p² = −1, and p³ = i. then 2^(|1) = exp((ln 2)p). the taylor series terms cycle through i, p, p², i, … so collect them: 2^(|1) ≈ 1.05566 i + 0.70278 p + 0.24156 p²

**this is correct.** every digit checks out, against the series, against a closed form, and against the actual 3×3 matrix exponential. but it's correct about a slightly different number system than the arms, and the difference matters. details below.

## why it works

`p` is the permutation matrix that moves `+ → | → −`:

```
      0 0 1
p  =  1 0 0        p³ = i
      0 1 0
```

anything of the form `a·i + b·p + c·p²` is a *circulant* matrix. adding and multiplying them never leaves that form, and they all commute. so really you're just working with triples `(a, b, c)`, multiplied by "add the exponents mod 3". that's exactly the cyclic sign product from [subtraction_and_multiplication](subtraction_and_multiplication.md), extended to mixtures. lean checks that the triple product is literally 3×3 matrix multiplication (`to_mat_mul`).

since `p³ = i`, the series for `exp(t·p)` sorts itself into three piles by power mod 3:

```
a = 1 + t³/3! + t⁶/6! + …   = (eᵗ + 2e^(−t/2) cos(√3t/2)) / 3
b = t + t⁴/4! + t⁷/7! + …   = (eᵗ + 2e^(−t/2) cos(√3t/2 − 2π/3)) / 3
c = t²/2! + t⁵/5! + …       = (eᵗ + 2e^(−t/2) cos(√3t/2 + 2π/3)) / 3
```

(this trick is called a roots-of-unity filter. the three functions are sometimes called "trigonometric functions of order 3".) with `t = ln 2` you get `1.0556582, 0.7027806, 0.2415612`. ✓

## the bonus facts

- **mass.** `a + b + c = 2` exactly. plug in `p = 1` and you get ordinary `2¹`.
- **plane.** `a + bω + cω² = 2^ω ≈ 0.5835 + 0.3994i` exactly. plug in `p = ω` and you get the compendium's 2^ω. so the matrix answer contains both.
- **cubic pythagoras.** `a³ + b³ + c³ − 3abc = 1`. that's the determinant, and `det exp(tp) = e^(t·trace p) = e⁰`. it's the order-3 version of `cosh² − sinh² = 1`. lean proves the algebra behind it: `det = mass × plane norm` (`det_eq`) and that det is multiplicative (`det_mul`).
- **|1 has a log**: `|1 = exp((2π/3√3)(p − p²))`, which is the pleccative version of `i = e^{iπ/2}`.

in general, triples split into (mass, plane point), i.e. ℝ × ℂ (`mass_mul`, `plane_mul`, `mass_plane_inj`). this is the discrete fourier transform for ℤ/3, and the plane from [the_plane_and_sign_shadow](the_plane_and_sign_shadow.md) is one of the two halves.

## the catch

matrix addition is not pleccative addition.

in the matrix world, `|1 + (−1)` is `p + p²`, not 0. nothing ever cancels, because a triple is a **pile**: it just remembers how much of each sign you have. so

- `2^(|1) · 2^(|1) = 2^(|2)` holds, since exponent laws work for pile addition (commuting matrices)
- but there's no exponential that respects the arms addition. that's the compendium's "E ≡ 1" theorem, and in our [why_addition_breaks](../basics/why_addition_breaks.md) it's the envelope argument.

and that isn't a limitation of this particular matrix idea. **no matrices can do pleccative addition**: matrix addition is associative, so any map that respects arms addition (even just on ±1, |1) sends +2 to the same matrix as 0 (`no_additive_embedding`). multiplication, on the other hand, goes in perfectly (`embed_mul`).

so read `1.05566 i + 0.70278 p + 0.24156 p²` as a pile. if you want one pleccative number out of it at the end, take its balance: `+0.35288`. the hypersum ball around that has radius `0.24156`.

### "we keep all three coefficients so the result can go straight into the next calculation"

that's the right instinct, and it's the same idea as the hyperaddition accumulator in [bits_and_bytes](../computing/bits_and_bytes.md): keep the pile, and only evaluate at the end. with triples you also get multiplication for free. two warnings, though:

1. **division can fail.** `(i + p + p²)(i − p) = 0`, so some nonzero piles have no inverse. the ones that can't be divided by are exactly the ones with mass 0 or plane point 0.
2. **evaluating early changes the answer.** snapping to an arms number after every step and then continuing gives different results from carrying the pile, because the arms isn't associative. pick one and stick to it.
