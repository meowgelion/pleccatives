/-
  exponents and roots

  * if exponents obey 2^(x+y) = 2^x · 2^y with pleccative addition in the exponent,
    then 2^(|n) = 2^(−n), but one step later
    everything squares to 1: the exponential collapses (`exp_collapse`).
    over the reals it's constant; on the integers only even/odd survives.
  * with the cyclic product, roots don't need imaginary numbers: every sign has
    exactly one square root (√(−1) = |1, √(|1) = −1, √(+1) = +1), and +1 has three
    cube roots: +1, |1, −1.
-/
import pleccative.sign_tables

set_option linter.unusedSimpArgs false

namespace pleccative
open arms

section collapse
variable {α : Type} (mo : mon α) (e : arms → α)
  (he : ∀ x y, e (x ⊙ y) = mo.mul (e x) (e y)) (h0 : e zero = mo.one)

include he h0 in
/-- **pleccative exponents = negative exponents, and then it all collapses** -/
theorem exp_collapse (n : Nat) :
    e (plec n) = e (minus n) ∧ e (plus n) = e (minus n) ∧
    mo.mul (e (plus n)) (e (plus n)) = mo.one := by
  have h := envelope mo e he h0
  refine ⟨?_, ?_, ?_⟩
  · rw [h (plec n), h (minus n)]; simp only [plec, minus, mag_of]
  · rw [h (plus n), h (minus n)]; simp only [plus, minus, mag_of]
  · rw [h (plus n)]; simp only [plus, mag_of]; split
    · exact mo.one_mul _
    · exact unit_sq mo e he h0

end collapse

/-! ### roots, cyclic product -/

theorem mul_self_of (s : sign) (m : Nat) : arms.mul (of s m) (of s m) = of (s * s) (m * m) := by
  cases m with
  | zero => simp [arms.mul]
  | succ k => exact code.mul_of_of s s _ _ (Nat.succ_pos k) (Nat.succ_pos k)

theorem mul_self_eq_one {m : Nat} : m * m = 1 ↔ m = 1 := by
  constructor
  · intro h
    cases m with
    | zero => simp at h
    | succ k => cases k with
      | zero => rfl
      | succ j => simp [Nat.mul_add, Nat.add_mul] at h; omega
  · rintro rfl; rfl

theorem square_root (x : arms) (t : sign) :
    arms.mul x x = of t 1 ↔ x = of (match t with | .pos => .pos | .neg => .plec | .plec => .neg) 1 := by
  rw [← of_sgn_mag x, mul_self_of]
  generalize x.sgn = s; generalize x.mag = m
  rw [of_eq_of, of_eq_of]
  simp only [Nat.one_ne_zero, and_false, false_or, Nat.lt_irrefl, Nat.zero_lt_one, and_true]
  constructor
  · rintro ⟨hs, hm⟩
    have hm' : m = 1 := mul_self_eq_one.1 hm.1
    subst hm'
    refine ⟨?_, rfl, by decide⟩
    cases s <;> cases t <;> first | rfl | exact absurd hs (by decide)
  · rintro ⟨hs, hm, -⟩
    subst hm
    refine ⟨?_, rfl, by decide⟩
    cases s <;> cases t <;> first | rfl | exact absurd hs (by decide)

example (x : arms) : arms.mul x x = minus 1 ↔ x = plec 1 := square_root x .neg
example (x : arms) : arms.mul x x = plec 1 ↔ x = minus 1 := square_root x .plec
example (x : arms) : arms.mul x x = plus 1 ↔ x = plus 1 := square_root x .pos

/-- the three cube roots of +1 -/
theorem cube_roots (x : arms) :
    arms.mul x (arms.mul x x) = plus 1 ↔ x = plus 1 ∨ x = plec 1 ∨ x = minus 1 := by
  rw [← of_sgn_mag x, mul_self_of]
  generalize x.sgn = s; generalize x.mag = m
  by_cases hm : m = 0
  · subst hm; simp [arms.mul, of_eq_of, zero_eq_of, plus, plec, minus]
  rw [code.mul_of_of _ _ _ _ (Nat.pos_of_ne_zero hm) (Nat.mul_pos (Nat.pos_of_ne_zero hm)
      (Nat.pos_of_ne_zero hm))]
  simp only [plus, plec, minus, of_eq_of]
  have key : m * (m * m) = 1 ↔ m = 1 := by
    constructor
    · intro h
      have : m * m = 1 := by
        cases m with
        | zero => simp at h
        | succ k => cases k with
          | zero => rfl
          | succ j => simp [Nat.mul_add, Nat.add_mul] at h; omega
      exact mul_self_eq_one.1 this
    · rintro rfl; rfl
  rw [key]
  have cube : s * (s * s) = .pos := by cases s <;> rfl
  rw [cube]
  constructor <;> intro h <;> cases s <;> simp_all <;> omega

/-! ### powers of each sign under each table -/

def spow (m : sign → sign → sign) (s : sign) : Nat → sign
  | 0 => .pos
  | n + 1 => m (spow m s n) s

theorem powers :
    (List.range 6).map (spow cyclic_t .plec) = [.pos, .plec, .neg, .pos, .plec, .neg] ∧
    (List.range 6).map (spow cyclic_t .neg) = [.pos, .neg, .plec, .pos, .neg, .plec] ∧
    (List.range 6).map (spow absorbing_t .plec) = [.pos, .plec, .plec, .plec, .plec, .plec] ∧
    (List.range 6).map (spow absorbing_t .neg) = [.pos, .neg, .pos, .neg, .pos, .neg] := by
  decide

end pleccative
