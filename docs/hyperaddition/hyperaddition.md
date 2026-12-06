# hyperaddition

lean: [`hyper.lean`](../../tests/lean/pleccative/hyper.lean), [`questions.lean`](../../tests/lean/pleccative/questions.lean)

## the idea

Every single pleccative addition does the same thing: it takes some amount off two different rays at once. `|5 + 4` takes 4 off the `|` side and 4 off the `+` side, and `|1` is left over.

So forget about adding two at a time. Dump all your numbers on a **pile** and keep a running total for each sign, `(P, N, Q)`. Then ask what the pile can turn into if you're allowed to cancel any amount between any two different signs, as many times as you want, until at most one sign is left.

The set of everything it can turn into is the **hypersum**. It's written `⧺`.

Since the hypersum only looks at the three totals, **order and brackets can't matter, by construction.** That's the whole point. The price is that the answer is a set.

## what's in it: triangles

Write `u, v, w` for how much you cancel between `+/−`, `+/|`, `−/|`. If you want to end at `+r`:

```
P − r = u + v
N     = u + w
Q     = v + w
```

Solving gives `u = (P − r + N − Q)/2` and so on. These are all ≥ 0 exactly when the three numbers `P − r, N, Q` satisfy the triangle inequalities. That gives:

**Theorem** (`hyper_pos_iff` etc.). `s·r` is in the hypersum ⟺ after taking `r` off ray `s`, the three totals are the sides of a (possibly flat) triangle. On the integers you also need the perimeter to be even.

**Corollary** (`zero_in_hyper_iff`). **A pile can cancel to nothing exactly when its totals form a triangle.** So `+3, −4, |5` can vanish completely (it's the 3-4-5 triangle). `+1, −1, |5` can't.

This is a cousin of Viro's *triangle hyperfield*, where `a ⧺ b` is every `c` such that `a, b, c` form a triangle. Here the triangle condition turns up again for a completely different reason.

## the ball

Rename the rays so the totals go `L ≥ M ≥ S`. Measure distance along the tripod like a tree: on the same ray it's the difference of sizes, and between rays you walk through 0, so it's the sum.

**Theorem** (`hyper_ball`). The hypersum is the ball of radius `S` around the point `B = (L − M)` on the biggest ray.

Over the integers it's only the points at distance `≡ S (mod 2)` from `B`, i.e. exactly the places a walk of `S` unit steps starting at `B` can end.

![](../../figures/hypersum_balls.svg)

Proof over the reals, from the triangle test:

- on the biggest ray, `L − r, M, S` is a triangle ⟺ `L − M − S ≤ r ≤ L − M + S`, i.e. `|r − B| ≤ S`
- on the middle ray, `L, M − r, S` is a triangle ⟺ `r ≤ M + S − L`, i.e. `B + r ≤ S`
- on the smallest ray, the same thing: `r ≤ M + S − L`

That's exactly the ball. The integer version adds the parity condition, and Lean checks the whole integer statement.

There are two pictures. If `L ≥ M + S` (one sign dominates), the ball is a segment on the winning ray that doesn't reach 0. If `L < M + S` (the totals form a real triangle), the ball spills through 0 onto all three rays.

I like the way this reads: **each unit of the smallest total is one unit of uncertainty.** `S` is exactly how much three-way cancellation the pile allows, and every bit of it can go either way.

## bracketings live inside it

Lean has a little tree type for expressions (any order, any brackets).

**Soundness** (`sound`). Every bracketing of every ordering evaluates to something in the hypersum of the totals. Each `+` is a legal cancellation, and cancellations stack.

**Completeness** (`complete`). If you're allowed to break numbers into unit pieces first (`+3 = +1 + +1 + +1`, which is fine since same-sign addition is ordinary), then every point of the hypersum is the value of some bracketing.

So the hypersum is precisely "every answer pleccative addition can give you, once you're allowed to regroup and split." For the example `|5, 4, −4`:

```
|5, 4, −4      totals: P = 4, N = 4, Q = 5
hypersum      = { |5, |3, |1, +1, −1, +3, −3 }      ball of radius 4 around |1, even distances
bracketings   = −3, |5, +3                           all inside
```

Without splitting, bracketings can miss points. More on that in [bracket_game](../hyperaddition/bracket_game.md).

**It really is n-ary.** No binary hyperoperation can produce the hypersum by iterating, because on two numbers the hypersum is a single number (`two_rays_single`: with at most two signs present there's exactly one answer). Iterating singletons gives single bracketings, and `+1, −1, |1` already has a three-element hypersum. So "addition, but multivalued" has to look at the whole pile at once. That's not a bug. It's what the no-go theorem says has to happen.

## the compendium's 3-input rules are all picks from the ball

With `L ≥ M ≥ S` on rays `ℓ, m, s`:

| rule | answer | where in the ball | Lean |
|---|---|---|---|
| Tug (`L ≥ M + S`) | `ℓ·(L − M − S)` | the near edge (closest to 0) | `tug_in_hyper` |
| Coalition (`L < M + S`) | `m·(M + S − L)` | the far tip on the middle ray | `coalition_in_hyper` |
| Balance | `ℓ·(L − M)` | the **center** | `balance_iff` |
| bracketing `(small + mid) + big`, three numbers | `ℓ·(L − M + S)` | the far edge on the winning ray | checked in Python |

**The integer twist:** Balance is the center of the ball, but on the integers you can only actually *reach* it when `S` is even (`balance_iff`). Balance quietly cancels `S` off all three rays at once, and doing a three-way cancel with pairwise moves takes `S/2` of each pair, which needs `S` even. For example, `+2, −1, |1` has Balance `+1`, but no sequence of integer cancellations gets there. You get `0` or `+2`.

## combination: the single-valued version

If you want one answer instead of a set, there's a canonical choice.

**Theorem** (`balance_unique`). Say a rule `f` takes a pile and returns a number, and

1. it only depends on the three totals (so it's bracket-free),
2. adding `+t, −t, |t` to the pile doesn't change the answer (three-way cancellation counts as nothing),
3. when a sign is missing, it gives the ordinary answer.

Then `f` is Balance: subtract the smallest total from all three, then add what's left (only two signs remain, so it's ordinary addition).

The proof is just: rules 2 and 3 pin `f` down completely.

So **the combination of a list is Balance of its totals.** It's associative in the strongest sense possible (any grouping, any order, same answer), it agrees with addition whenever only two signs are involved, and it sits at the center of the hypersum. What it *isn't* is a binary operation you can apply two at a time. The no-go theorem rules that out for anything.

Tug also satisfies 1 and 3 but not 2, which is why it doesn't contradict uniqueness.
