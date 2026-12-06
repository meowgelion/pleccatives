/-
  orderings, and what changes with n signs

  * no strict order on the arms survives adding: −1 and |1 are different, so one
    is smaller, but adding +1 to both gives 0 and 0 (`no_compatible_order`).
    (the compendium's "cyclic dominance" isn't an order for the same kind of reason.)
  * storage: n rays fit a b-bit word with nothing wasted exactly when n divides 2^b − 1.
    two signs never fit (2^b − 1 is odd): that's why two's complement is lopsided
    (−128..127) and sign-magnitude has two zeros. three signs fit every even width,
    five fit every width that's a multiple of 4, seventeen every multiple of 8.
-/
import pleccative.exponents

namespace pleccative
open arms

/-- **no strict total order that adding respects** -/
theorem no_compatible_order :
    ¬ ∃ lt : arms → arms → Prop,
        (∀ x, ¬ lt x x) ∧ (∀ x y, x ≠ y → lt x y ∨ lt y x) ∧
        (∀ x y z, lt x y → lt (x ⊙ z) (y ⊙ z)) := by
  intro ⟨lt, irr, tot, add⟩
  rcases tot (minus 1) (plec 1) (by decide) with h | h
  · have := add _ _ (plus 1) h
    rw [show minus 1 ⊙ plus 1 = zero by decide, show plec 1 ⊙ plus 1 = zero by decide] at this
    exact irr _ this
  · have := add _ _ (plus 1) h
    rw [show minus 1 ⊙ plus 1 = zero by decide, show plec 1 ⊙ plus 1 = zero by decide] at this
    exact irr _ this

theorem two_never_fits (b : Nat) (hb : 0 < b) : (2 ^ b - 1) % 2 = 1 := by
  have : 2 ^ b % 2 = 0 := by
    cases b with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; simp
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  omega

theorem five_fits (k : Nat) : (16 ^ k - 1) % 5 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp : 0 < 16 ^ k := Nat.pow_pos (by decide)
    rw [h]; omega

theorem seventeen_fits (k : Nat) : (256 ^ k - 1) % 17 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 256 ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp : 0 < 256 ^ k := Nat.pow_pos (by decide)
    rw [h]; omega

example : (2 ^ 8 - 1) % 3 = 0 ∧ (2 ^ 8 - 1) % 5 = 0 ∧ (2 ^ 8 - 1) % 15 = 0 ∧ (2 ^ 8 - 1) % 17 = 0 ∧
    (2 ^ 8 - 1) % 7 ≠ 0 := by decide

end pleccative
