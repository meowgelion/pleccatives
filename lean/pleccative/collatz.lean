/-
  pleccative collatz (for the tweet)

  collatz: x ↦ x/2 if the size is even, else 3x + 1.
  * with "3x keeps the ray" and "+1" meaning pleccative addition of +1, the + and −
    rays are exactly ordinary collatz on ℤ (`line_coll`), and the | ray is an exact
    copy of the − ray (`coll_swap`). so this version is just two copies of the
    known problem. its cycles are the known ones: 1, −1, −5, −17 (and |1, |5, |17).
  * if tripling also turns the ray (multiply by |3), the sizes follow 3m − 1, 3m − 1,
    3m + 1, … depending on which ray you're on. that one is a genuinely different
    collatz-type map. the kernel checks its two known cycles below.
-/
import pleccative.exponents

set_option linter.unusedSimpArgs false

namespace pleccative
open arms

/-- halve the size, keep the ray -/
def halve (x : arms) : arms := of x.sgn (x.mag / 2)

/-- x/2 if the size is even, else 3x + u, where 3x keeps the ray -/
def coll (u x : arms) : arms := if x.mag % 2 = 0 then halve x else scale 3 x ⊙ u

/-- the rotating version: odd steps multiply by |3, so the ray turns -/
def coll_rot (x : arms) : arms := if x.mag % 2 = 0 then halve x else arms.mul (plec 3) x ⊙ plus 1

theorem halve_of (s : sign) (m : Nat) : halve (of s m) = of s (m / 2) := by
  cases m with
  | zero => simp [halve]
  | succ k => simp only [halve, mag_of, sgn_of (Nat.succ_pos k)]

theorem mag_map (σ : sign → sign) (x : arms) : (map σ x).mag = x.mag := by
  simp [map]

theorem map_halve (σ : sign → sign) (x : arms) : map σ (halve x) = halve (map σ x) := by
  rw [← of_sgn_mag x]; generalize x.sgn = s; generalize x.mag = m
  rw [halve_of, map_of, map_of, halve_of]

theorem map_scale (σ : sign → sign) (k : Nat) (x : arms) : map σ (scale k x) = scale k (map σ x) := by
  rw [← of_sgn_mag x]; generalize x.sgn = s; generalize x.mag = m
  rw [scale_of, map_of, map_of, scale_of]

theorem coll_map (σ : sign → sign) (hσ : ∀ a b, σ a = σ b → a = b) (u x : arms) :
    map σ (coll u x) = coll (map σ u) (map σ x) := by
  unfold coll
  rw [mag_map]
  split
  · exact map_halve σ x
  · rw [map_comb σ hσ, map_scale]

/-- swapping − and | leaves +1 alone, so it commutes with collatz: the | ray copies the − ray -/
theorem coll_swap (x : arms) : map swap_nq (coll (plus 1) x) = coll (plus 1) (map swap_nq x) := by
  have : map swap_nq (plus 1) = plus 1 := rfl
  rw [coll_map swap_nq (by intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)),
    this]

/-- ordinary collatz on ℤ -/
def icoll (n : Int) : Int := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- **on the + and − rays it's exactly ordinary collatz** -/
theorem line_coll (m : Nat) :
    line .pos .neg (coll (plus 1) (of .pos m)) = icoll (line .pos .neg (of .pos m)) ∧
    line .pos .neg (coll (plus 1) (of .neg m)) = icoll (line .pos .neg (of .neg m)) := by
  constructor <;>
  simp only [coll, icoll, mag_of, halve_of, scale_of, plus, comb_of, reduceCtorEq, if_true,
    if_false, line_of] <;>
  (repeat' split) <;> simp only [line_of, reduceCtorEq, if_true, if_false] at * <;> omega

/-! ### the cycles -/

/-- apply f n times -/
def iter_n (f : arms → arms) : Nat → arms → arms
  | 0, x => x
  | n + 1, x => iter_n f n (f x)

example : iter_n (coll (plus 1)) 3 (plus 1) = plus 1 := by decide
example : iter_n (coll (plus 1)) 2 (minus 1) = minus 1 := by decide
example : iter_n (coll (plus 1)) 5 (minus 5) = minus 5 := by decide
example : iter_n (coll (plus 1)) 18 (minus 17) = minus 17 := by decide
example : iter_n (coll (plus 1)) 18 (plec 17) = plec 17 := by decide

/-- the rotating version's short cycle: +1 → |2 → |1 → −2 → −1 → +4 → +2 → +1 -/
example : (List.range 8).map (fun n => iter_n coll_rot n (plus 1)) =
    [plus 1, plec 2, plec 1, minus 2, minus 1, plus 4, plus 2, plus 1] := by decide

/-- and its long one: 31 steps from +41 back to +41 -/
example : iter_n coll_rot 31 (plus 41) = plus 41 := by decide

/-! ### the rotating family: all its variants are relabellings of one map -/

/-- x/2 if even, else k·x + u (k can turn the ray) -/
def coll_r (k u x : arms) : arms := if x.mag % 2 = 0 then halve x else arms.mul k x ⊙ u

example : coll_rot = coll_r (plec 3) (plus 1) := rfl

/-- multiplying everything by a fixed sign s (a rotation) commutes with the map -/
theorem coll_r_rotate (s : sign) (k u x : arms) :
    map (fun t => s * t) (coll_r k u x) = coll_r k (map (fun t => s * t) u) (map (fun t => s * t) x) := by
  have inj : ∀ a b, s * a = s * b → a = b := fun a b h => sign.mul_left_cancel h
  unfold coll_r
  rw [mag_map]
  split
  · exact map_halve _ x
  · rw [map_comb _ inj]
    congr 1
    rw [← of_sgn_mag x]; generalize x.sgn = t; generalize x.mag = n
    rw [← of_sgn_mag k]; generalize k.sgn = a; generalize k.mag = m
    by_cases hm : m = 0
    · subst hm; simp [arms.mul, map]
    by_cases hn : n = 0
    · subst hn; simp [arms.mul, map]
    rw [map_of, code.mul_of_of _ _ _ _ (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn), map_of,
      code.mul_of_of _ _ _ _ (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)]
    congr 1
    cases s <;> cases a <;> cases t <;> rfl

/-- swapping | and − (the mirror) turns ×|3 into ×(−3) -/
theorem coll_r_mirror (k u x : arms) :
    map swap_nq (coll_r k u x) = coll_r (map swap_nq k) (map swap_nq u) (map swap_nq x) := by
  have inj : ∀ a b, swap_nq a = swap_nq b → a = b := by
    intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  unfold coll_r
  rw [mag_map]
  split
  · exact map_halve _ x
  · rw [map_comb _ inj]
    congr 1
    rw [← of_sgn_mag x]; generalize x.sgn = t; generalize x.mag = n
    rw [← of_sgn_mag k]; generalize k.sgn = a; generalize k.mag = m
    by_cases hm : m = 0
    · subst hm; simp [arms.mul, map]
    by_cases hn : n = 0
    · subst hn; simp [arms.mul, map]
    rw [map_of, code.mul_of_of _ _ _ _ (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn), map_of,
      map_of, code.mul_of_of _ _ _ _ (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)]
    congr 1
    cases a <;> cases t <;> rfl

/-- so: rotating the other way (×(−3)) is the mirror image of ×|3 … -/
example (x : arms) : map swap_nq (coll_r (plec 3) (plus 1) x) =
    coll_r (minus 3) (plus 1) (map swap_nq x) := coll_r_mirror _ _ _
/-- … and adding |1 instead of +1 is a rotation of it -/
example (x : arms) : map (fun t => sign.plec * t) (coll_r (plec 3) (plus 1) x) =
    coll_r (plec 3) (plec 1) (map (fun t => sign.plec * t) x) := coll_r_rotate _ _ _ _

end pleccative
