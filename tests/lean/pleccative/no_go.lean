/-
  Why "real" addition can't exist here.

  The whole obstruction is one line you learn in a first algebra course:
  in anything associative with an identity, inverses are unique.
  +1 has two inverses (−1 and |1), so something has to give.
-/
import pleccative.assoc

namespace pleccative

/-- A bare-bones monoid. (No Mathlib here, so we roll our own.) -/
structure mon (cap : Type) where
  mul : cap → cap → cap
  one : cap
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

/-- inverses are unique: if q·p = 1 and p·n = 1 then q = n -/
theorem mon.inv_unique {α : Type} (mo : mon α) {p q n : α}
    (h1 : mo.mul q p = mo.one) (h2 : mo.mul p n = mo.one) : q = n := by
  calc q = mo.mul q mo.one := (mo.mul_one q).symm
    _ = mo.mul q (mo.mul p n) := by rw [h2]
    _ = mo.mul (mo.mul q p) n := (mo.mul_assoc q p n).symm
    _ = mo.mul mo.one n := by rw [h1]
    _ = n := mo.one_mul n

open arms

/-- **No-go.** There is no associative operation on the arms that has zero as
    identity and lets +1 cancel against both −1 and |1.
    (Any one of those three wishes has to go.) -/
theorem no_assoc_addition :
    ¬ ∃ mo : mon arms, mo.one = zero ∧
        mo.mul (plec 1) (plus 1) = zero ∧ mo.mul (plus 1) (minus 1) = zero := by
  intro ⟨mo, h1, ha, hb⟩
  rw [← h1] at ha hb
  have : plec 1 = minus 1 := mo.inv_unique ha hb
  exact absurd this (by decide)

/-- In particular ⊙ itself can't be associative (we already know, but here it
    falls out of the general fact). -/
theorem comb_not_monoid :
    ¬ ∃ mo : mon arms, mo.mul = comb ∧ mo.one = zero := by
  intro ⟨mo, hm, h1⟩
  exact no_assoc_addition ⟨mo, h1, by rw [hm]; decide, by rw [hm]; decide⟩

/-- **The minus sign doesn't fit in three signs.**
    Suppose your signs form a cyclic group {1, w, w²} with w³ = 1 and w ≠ 1
    (that's what "three signs, multiplied cyclically" means). An honest minus
    sign m squares to 1. Then m has to be 1. So "+" and "−" collapse, which is
    exactly what happens in the 4-element field F₄ (where x + x = 0). -/
theorem minus_collapses {α : Type} (mo : mon α) (w m : α)
    (hw3 : mo.mul w (mo.mul w w) = mo.one) (hw1 : w ≠ mo.one)
    (hm : m = mo.one ∨ m = w ∨ m = mo.mul w w)
    (hmm : mo.mul m m = mo.one) : m = mo.one := by
  rcases hm with h | h | h
  · exact h
  · -- m = w, so w² = 1, so w = w³ = 1
    subst h
    exfalso; apply hw1
    calc m = mo.mul m mo.one := (mo.mul_one m).symm
      _ = mo.mul m (mo.mul m m) := by rw [hmm]
      _ = mo.one := hw3
  · -- m = w², so w⁴ = 1, but w⁴ = w·w³ = w
    subst h
    exfalso; apply hw1
    have h4 : mo.mul (mo.mul w w) (mo.mul w w) = w := by
      calc mo.mul (mo.mul w w) (mo.mul w w)
          = mo.mul (mo.mul (mo.mul w w) w) w := by rw [mo.mul_assoc (mo.mul w w) w w]
        _ = mo.mul (mo.mul w (mo.mul w w)) w := by rw [mo.mul_assoc w w w]
        _ = mo.mul mo.one w := by rw [hw3]
        _ = w := mo.one_mul w
    rw [← h4]; exact hmm

end pleccative
