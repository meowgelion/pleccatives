# checking numbers from the compendium

Things the compendium states or reports that I re-checked independently. All of them are in `scripts/check_all.py`.

## confirmed

- `2^ω ≈ 0.5835 + 0.3994i` (principal branch). ✓
- `ω^ω = −e^{−π/√3}·ω ≈ −0.1630ω`. ✓ Exactly: `ω·log ω = ω·(2πi/3) = −π/√3 − πi/3`, so `ω^ω = e^{−π/√3}·e^{−iπ/3}`, and `e^{−iπ/3} = −ω`.
- the Eisenstein factorizations of 7, 13, 19, 3 ✓ (also in Lean)
- `(+1 + (−1)) + |1 = |1` vs `+1 + ((−1) + |1) = +1` ✓ (Lean)
- the absorbing product's distributivity counterexample ✓ (Lean)
- cyclic multiplication distributes over the Arms addition ✓ (Lean, `mul_comb`)
- the even-size sign-group no-go: I proved a small version of the same idea (`minus_collapses`, `no_group_with_minus`)

## the dynamics threshold: confirmed, with a proof

The compendium reports that the orbit of 0 under `z ↦ z² + c` (cyclic squaring, pleccative addition) stays bounded for `c = −r` or `c = |r` exactly when `0 ≤ r ≤ √(9 + 6√3)/4 ≈ 1.1009`. It says the endpoint needs independent checking. Here's a self-contained argument.

Squaring: `(+m)² = +m²`, `(−m)² = |m²`, `(|m)² = −m²`.

**`c = +r`.** Everything stays on the `+` ray and it's the ordinary map `m ↦ m² + r`. Bounded iff `r ≤ 1/4`, same as the real Mandelbrot set.

**`c = −r`.** From 0 you go to `−r`. Then from a point on the `−` ray with size `m`:
- if `m² < r`: next is `−(r − m²)`
- if `m² > r`: next is `|(m² − r)`, and then `−((m² − r)² + r)`

and from `|m` you always go to `−(m² + r)`. So the orbit lives on `−`, `|` and 0.

- **`r ≤ 1`**: if `m ≤ r` then `m² ≤ r² ≤ r`, so the next size `r − m²` is in `[0, r]` again. Bounded.
- **`r > 1`**: the first step lands at size `m₀ = r > √r`, and from then on, every two steps follow `h(m) = (m² − r)² + r`. Since `h(m) ≥ r > √r`, you never leave that branch. `h` is increasing and `h(r) − r = (r² − r)² ≥ 0`, so the sizes climb. So the orbit is bounded iff `h` has a fixed point at or above `r`.

  Let `g(m) = h(m) − m`. It's convex for `m > √r`, `g(r) ≥ 0`, and `g'(r) = 4r²(r − 1) − 1 < 0` for `r` up to about 1.18, which covers the whole range we care about. So a fixed point exists iff the minimum of `g` is ≤ 0. The boundary case is a double root, `g = g' = 0`. Eliminating `m` (resultant) gives

  ```
  256 r⁴ − 288 r² − 27 = 0     ⟹     r² = (9 + 6√3)/16
  ```

  so `r* = √(9 + 6√3)/4 ≈ 1.100917`, with the touching point at `m ≈ 1.1483 ≥ r*`. ✓

**`c = |r`.** Swapping `−` and `|` (complex conjugation in the Plane) is a symmetry of both the addition and the cyclic multiplication. So this case is the same picture with the rays relabelled, and the threshold is the same.

One heads-up if you simulate this: near `r*` the orbit escapes *really* slowly. With a few thousand iterations a bisection gives about 1.100918 instead of 1.100917, and on the `+` ray you get 0.2500006 instead of 0.25. That's the usual slow escape near a tangency, not an error in the formula.

## couldn't reproduce

- "147 failures out of 484 ordered pairs" (quoted from another source). 484 = 22², and 22 = 1 + 3·7 is the number of Arms elements with sizes up to 7. But I couldn't find a natural count of ordered pairs that gives 147. Counting failing *triples* on that set gives 1722 of 10648. If anyone knows what was counted, I'll add it.
- I didn't attempt the prime-angle computations, the cubic residue check, or the attention experiment. They're still "reported, not reproduced".
