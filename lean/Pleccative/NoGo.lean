/-
  Why "real" addition can't exist here.

  The whole obstruction is one line you learn in a first algebra course:
  in anything associative with an identity, inverses are unique.
  +1 has two inverses (−1 and |1), so something has to give.
-/
import Pleccative.Assoc

namespace Pleccative

/-- A bare-bones monoid. (No Mathlib here, so we roll our own.) -/
structure Mon (M : Type) where
  mul : M → M → M
  one : M
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

/-- inverses are unique: if q·p = 1 and p·n = 1 then q = n -/
theorem Mon.inv_unique {M : Type} (S : Mon M) {p q n : M}
    (h1 : S.mul q p = S.one) (h2 : S.mul p n = S.one) : q = n := by
  calc q = S.mul q S.one := (S.mul_one q).symm
    _ = S.mul q (S.mul p n) := by rw [h2]
    _ = S.mul (S.mul q p) n := (S.mul_assoc q p n).symm
    _ = S.mul S.one n := by rw [h1]
    _ = n := S.one_mul n

open Arms

/-- **No-go.** There is no associative operation on the Arms that has zero as
    identity and lets +1 cancel against both −1 and |1.
    (Any one of those three wishes has to go.) -/
theorem no_assoc_addition :
    ¬ ∃ S : Mon Arms, S.one = zero ∧
        S.mul (Q 1) (P 1) = zero ∧ S.mul (P 1) (N 1) = zero := by
  intro ⟨S, h1, ha, hb⟩
  rw [← h1] at ha hb
  have : Q 1 = N 1 := S.inv_unique ha hb
  exact absurd this (by decide)

/-- In particular ⊙ itself can't be associative (we already know, but here it
    falls out of the general fact). -/
theorem comb_not_monoid :
    ¬ ∃ S : Mon Arms, S.mul = comb ∧ S.one = zero := by
  intro ⟨S, hm, h1⟩
  exact no_assoc_addition ⟨S, h1, by rw [hm]; decide, by rw [hm]; decide⟩

/-- **The minus sign doesn't fit in three signs.**
    Suppose your signs form a cyclic group {1, w, w²} with w³ = 1 and w ≠ 1
    (that's what "three signs, multiplied cyclically" means). An honest minus
    sign m squares to 1. Then m has to be 1. So "+" and "−" collapse, which is
    exactly what happens in the 4-element field F₄ (where x + x = 0). -/
theorem minus_collapses {M : Type} (S : Mon M) (w m : M)
    (hw3 : S.mul w (S.mul w w) = S.one) (hw1 : w ≠ S.one)
    (hm : m = S.one ∨ m = w ∨ m = S.mul w w)
    (hmm : S.mul m m = S.one) : m = S.one := by
  rcases hm with h | h | h
  · exact h
  · -- m = w, so w² = 1, so w = w³ = 1
    subst h
    exfalso; apply hw1
    calc m = S.mul m S.one := (S.mul_one m).symm
      _ = S.mul m (S.mul m m) := by rw [hmm]
      _ = S.one := hw3
  · -- m = w², so w⁴ = 1, but w⁴ = w·w³ = w
    subst h
    exfalso; apply hw1
    have h4 : S.mul (S.mul w w) (S.mul w w) = w := by
      calc S.mul (S.mul w w) (S.mul w w)
          = S.mul (S.mul (S.mul w w) w) w := by rw [S.mul_assoc (S.mul w w) w w]
        _ = S.mul (S.mul w (S.mul w w)) w := by rw [S.mul_assoc w w w]
        _ = S.mul S.one w := by rw [hw3]
        _ = w := S.one_mul w
    rw [← h4]; exact hmm

end Pleccative
