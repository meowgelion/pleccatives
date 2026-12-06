/-
  Normal form helpers. Every number is `of s m` for a sign `s` and a size `m`,
  and `comb_of` says what ⊙ does in that language. Almost every later proof is
  "rewrite with comb_of, split the ifs, omega".
-/
import pleccative.basic

set_option linter.unusedSimpArgs false

namespace pleccative.arms

/-- which ray a number lives on (zero gets `pos`, it doesn't matter) -/
def sgn : arms → sign
  | zero    => .pos
  | ray s _ => s

@[simp] theorem of_sgn_mag (x : arms) : of x.sgn x.mag = x := by
  cases x <;> rfl

@[simp] theorem of_zero (s : sign) : of s 0 = zero := rfl

@[simp] theorem mag_zero : zero.mag = 0 := rfl

@[simp] theorem sgn_zero : zero.sgn = .pos := rfl

theorem sgn_of {s : sign} {m : Nat} (h : 0 < m) : (of s m).sgn = s := by
  cases m with
  | zero => omega
  | succ k => rfl

theorem comb_of (s t : sign) (m n : Nat) :
    of s m ⊙ of t n =
      if s = t then of s (m + n) else if n ≤ m then of s (m - n) else of t (n - m) := by
  cases m with
  | zero => cases n <;> by_cases h : s = t <;> simp [of, h] <;> subst h <;> rfl
  | succ a =>
    cases n with
    | zero => by_cases h : s = t <;> simp [of, h]
    | succ b =>
      by_cases h : s = t
      · subst h; simp [of, comb]; omega
      · simp only [of, comb, h, if_false]
        by_cases h1 : b < a <;> by_cases h2 : a < b
        · omega
        · rw [if_pos h1, if_pos (by omega : b + 1 ≤ a + 1),
              show a + 1 - (b + 1) = (a - b - 1) + 1 by omega]
        · rw [if_neg h1, if_pos h2, if_neg (by omega : ¬ b + 1 ≤ a + 1),
              show b + 1 - (a + 1) = (b - a - 1) + 1 by omega]
        · have : a = b := by omega
          subst this; simp [of]

theorem of_eq_of {s t : sign} {m n : Nat} :
    of s m = of t n ↔ (m = 0 ∧ n = 0) ∨ (s = t ∧ m = n ∧ 0 < m) := by
  cases m <;> cases n <;> simp [of]

theorem of_eq_zero {s : sign} {m : Nat} : of s m = zero ↔ m = 0 := by
  cases m <;> simp [of]

theorem zero_eq_of {s : sign} {m : Nat} : zero = of s m ↔ m = 0 := by
  cases m <;> simp [of]

theorem ite_comb (p : Prop) [Decidable p] (x y z : arms) :
    (if p then x else y) ⊙ z = if p then x ⊙ z else y ⊙ z := by split <;> rfl

theorem comb_ite (p : Prop) [Decidable p] (x y z : arms) :
    z ⊙ (if p then x else y) = if p then z ⊙ x else z ⊙ y := by split <;> rfl

/-- same ray: it's just addition -/
theorem of_add (s : sign) (m n : Nat) : of s m ⊙ of s n = of s (m + n) := by
  simp [comb_of]

/-- two different rays, equal sizes: they wipe each other out -/
theorem of_cancel {s t : sign} (h : s ≠ t) (n : Nat) : of s n ⊙ of t n = zero := by
  simp [comb_of, h]

end pleccative.arms
