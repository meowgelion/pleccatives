# bits and bytes

lean: [`bits.lean`](../../tests/lean/pleccative/bits.lean) · c: [`plec.h`](../../c/plec.h), [`test.c`](../../c/test.c), [`bench.c`](../../c/bench.c)

goal: store pleccative integers in 8, 16, 32, 64 and 128 bits, keep the math fast, and never return garbage.

## first, the bad news (it's a theorem)

two's complement works because wraparound addition is associative and ordinary addition fits inside it, so the cpu's adder just does the right thing. **that can't happen for pleccatives.** if any map from the arms into anything associative respects addition, even only on numbers of size ≤ 1, then it sends `+2` and `0` to the same place (`no_twos_complement`). the special case for n-bit wraparound addition is `no_wraparound_code`.

it's the same one-line obstruction as always: `+1` has two opposites. so every encoding has to look at the signs and compare sizes. the question is just how cheaply.

## the ideas

**idea 1: second-highest bit as a "plec" flag.** this works. concretely: if the top two bits agree (`00` or `11`), it's an ordinary two's complement number, and the native adder handles ordinary + ordinary. `01` means pleccative. `10` is spare (use it for errors). you're right that pleccatives need converting ("inverting") on the slow path, and the theorem says no layout can avoid that. ranges: `+` gets 0..2ⁿ⁻²−1, while `−` and `|` get 1..2ⁿ⁻².

**idea 3: a separate flag.** also works. it's the "sign-magnitude" idea, and it's how floating point stores signs. two practical problems: the struct no longer fits in the standard unit (a 32-bit value plus a flag byte pads out to 8 bytes), and the slow path branches. the real slowdown for ordinary numbers is about **2.2×**, not 56%. for mixed data it's about **18×** (numbers below).

**idea 2 (mine): thirds.** for an n-bit word, let `M = (2ⁿ − 1)/3`. split the codes into zero plus three equal blocks:

```
0               →  0
1     .. M      →  +1 .. +M
M+1   .. 2M     →  |1 .. |M
2M+1  .. 3M     →  −1 .. −M
```

| bits | M | block ends |
|---|---|---|
| 8 | 85 | `0x55 0xaa 0xff` |
| 16 | 21 845 | `0x5555 0xaaaa 0xffff` |
| 32 | 1 431 655 765 | `0x55555555 …` |
| 64 | 6 148 914 691 236 517 205 | `0x5555555555555555 …` |
| 128 | ≈ 1.13 × 10³⁸ | `0x5555…5555 …` |

why this is nice:

- **it fits exactly.** `2ⁿ − 1` is divisible by 3 whenever n is even, because `4 ≡ 1 (mod 3)` (`thirds_fit`). all the standard widths are even, so every bit pattern is a valid number and none are wasted. it holds the most range possible: `3M + 1 = 2ⁿ`.
- **one zero, equal ranges.** all three rays get `1..M`, so the six symmetries of the signs survive.
- **multiplying by `|1` is "add M, wrap around"** (`rot_spec`). the block order `+ | −` is the cyclic sign order.
- **decoding is two compares**: the ray is `(c > M) + (c > 2M)`.
- **adding works straight on the codes.** same ray: `x + size(y)`. different rays: the bigger code loses the smaller size, `x − size(y)`. tie: `0`.

the last point is proved for every `M` (`add_spec`). so is the exact branchless form the c code uses (`add_bl_eq`), which has no zero special cases at all, since zero is just "size 0 on the + ray".

**the tag layout** (top two bits = sign: `00 +`, `01 |`, `10 −`, `11` = error) is the other good option. it has 25% less range (`M = 2ⁿ⁻² − 1`), but it gets a spare error code for free. `bench.c` includes it.

## multiplication, division, subtraction

all on codes, all proved in lean:

- **multiply** (`mulc_spec`): add the block numbers mod 3, multiply the sizes. `(−3)(−4) = |12`.
- **divide** (`div_mod`): `x = q·y + r`, where `q` gets sign `sign(x)/sign(y)` and size `|x| div |y|`, and `r` stays on x's ray with size `|x| mod |y|`. the remainder is on x's own ray, so putting it back is ordinary same-ray addition. sign division uses `+⁻¹ = +`, `|⁻¹ = −`, `−⁻¹ = |`.
- **subtract** returns a set: one answer, or two when you undershoot (`|1 − |2 = ±1`, see [subtraction_and_multiplication](../algebra/subtraction_and_multiplication.md)).

## "make sure failures don't happen"

every operation in `plec.h` is total:

- a result too big for the word **saturates** to the largest size on the correct ray and sets `plec_overflow`
- division by zero returns `0` and sets `plec_div_zero`
- there's no undefined behaviour (clean under `-fsanitize=address,undefined`)

how it's checked (`c/test.c`):

| width | what's tested |
|---|---|
| 8 | **every pair**: add, mul, divmod, sub, rot, swap, overflow flags, commutativity, automorphisms. subtraction vs brute force over all 256 candidates. **every triple** (16.7M) for the associator theorem |
| 16 | **every pair for addition** (4.3 billion, `full16=1 ./test`), plus 50M random pairs for everything |
| 32, 64, 128 | every pair of 18 boundary codes (`0, 1, M−1, M, M+1, 2M, 2M+1, 3M`, …) + 5M random pairs each |

that's 977 million checks by default and 5.27 billion with `full16`. all pass under gcc, clang and the sanitizers. i also planted six bugs on purpose (off-by-one at a block edge, wrong tie result, wrong overflow test, wrong subtraction size, remainder on the wrong ray, broken parity in the accumulator), and the tests caught every one. separately, `python/check_c_vs_python.py` compares the c code against the independent python version.

## speed

`c/bench.c`, 32-bit, adding two arrays of 1M numbers, ns per add (`gcc -O3 -march=native`, one shared xeon core, so treat it as rough):

| | mixed signs | 95% ordinary | ordinary only |
|---|---|---|---|
| plain int32 | 0.51 | 0.50 | 0.51 |
| **thirds** | **0.60 (1.2×)** | **0.59 (1.2×)** | **0.59 (1.2×)** |
| tag | 0.56 (1.1×) | 0.55 (1.1×) | 0.58 (1.1×) |
| idea 1 | 10.0 (20×) | 2.8 (5.6×) | 1.2 (2.4×) |
| idea 3 | 9.0 (18×) | 2.4 (4.7×) | 1.1 (2.2×) |

why: thirds and tag are branch-free, so the compiler turns them into vector code (8 adds at once). the fast-path designs branch on "is anything pleccative?", which stops vectorization and mispredicts on mixed data. you could write ideas 1 and 3 branch-free too, but they'd still need negations to convert to sign + size, so i'd expect them to land at or above thirds. at `-O2`, without vectorization, thirds is about 4–7 ns and everything is slower. full output is in `c/bench_results.txt`.

## the trick for sums: don't add one at a time

addition isn't associative, so adding a long list one at a time is a chain where each step waits for the last (5.9 ns/number). but the hyperaddition accumulator just keeps three running totals, one per ray. that's associative, order-free and parallel:

| | ns/number |
|---|---|
| fold left to right | 5.9 |
| accumulator, 128-bit totals | 1.4 |
| accumulator, 64-bit totals | 1.1 |

at the end, ask it for Balance (`plec_acc_balance`), the ball radius (`plec_acc_radius`), or whether a given number is a possible answer (`plec_acc_contains`). the 128-bit totals mean you can add 2⁶⁴ 64-bit numbers before anything can overflow. a pile of three counters is also mergeable, which matters for distributed stuff (see [ideas](../ideas.md)).

## using it

```c
#include "plec.h"

plec_status st = plec_ok;
plec32 a = plec32_make(plec_ray_plec, 5, &st);   // |5
plec32 b = plec32_make(plec_ray_pos, 4, &st);    // +4
plec32 c = plec32_add(a, b, &st);                // |1
plec32 d = plec32_mul(c, c, &st);                // −1   (| times | is −)
plec32_set s = plec32_sub(plec32_make(plec_ray_plec, 1, &st),
                          plec32_make(plec_ray_plec, 2, &st), &st);  // s.n == 2: +1 and −1
if (st & plec_overflow) { /* something saturated */ }
```

same api for `plec8`, `plec16`, `plec64`, `plec128` (the last needs gcc/clang for `unsigned __int128`).
