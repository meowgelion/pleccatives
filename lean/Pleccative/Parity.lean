/-
  The only thing you can count.

  Suppose you want a map f from the (integer) Arms into some associative world
  (any monoid at all) that respects ⊙. How much information can f keep?

  Answer: one bit. f only sees whether the size is even or odd.
  And that bit really is respected: parity of the size is a homomorphism to ℤ/2.

  (Over the reals the same argument kills even that bit, since every real is
  twice another real. So on the real Arms every such f is constant. That matches
  the "exponential maps are trivial" result in the compendium; the integer
  version is the one place a little information survives.)
-/
import Pleccative.NoGo

namespace Pleccative
open Arms

/-- parity of the size respects ⊙ -/
theorem mag_comb_parity (x y : Arms) : (x ⊙ y).mag % 2 = (x.mag + y.mag) % 2 := by
  rw [← of_sgn_mag x, ← of_sgn_mag y, comb_of]
  simp only [mag_of]
  (repeat' split) <;> simp only [mag_of] <;> omega

/-- so `x ↦ (size is odd)` is a homomorphism into (Bool, xor) ≅ ℤ/2 -/
theorem parity_hom (x y : Arms) :
    ((x ⊙ y).mag % 2 == 1) = xor (x.mag % 2 == 1) (y.mag % 2 == 1) := by
  rw [mag_comb_parity]
  have h1 := Nat.mod_two_eq_zero_or_one x.mag
  have h2 := Nat.mod_two_eq_zero_or_one y.mag
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [h1, h2, Nat.add_mod]

section envelope

variable {M : Type} (S : Mon M) (f : Arms → M)
  (hf : ∀ x y, f (x ⊙ y) = S.mul (f x) (f y)) (h0 : f zero = S.one)

include hf in
theorem images_commute (x y : Arms) : S.mul (f x) (f y) = S.mul (f y) (f x) := by
  rw [← hf, ← hf, comb_comm]

include hf h0 in
/-- the three unit numbers all go to the same place -/
theorem units_agree : f (P 1) = f (N 1) ∧ f (N 1) = f (Q 1) := by
  have pn : S.mul (f (P 1)) (f (N 1)) = S.one := by rw [← hf, ← h0]; rfl
  have pq : S.mul (f (P 1)) (f (Q 1)) = S.one := by rw [← hf, ← h0]; rfl
  have nq : S.mul (f (N 1)) (f (Q 1)) = S.one := by rw [← hf, ← h0]; rfl
  have np : S.mul (f (N 1)) (f (P 1)) = S.one := by rw [images_commute S f hf]; exact pn
  have qp : S.mul (f (Q 1)) (f (P 1)) = S.one := by rw [images_commute S f hf]; exact pq
  have qn : S.mul (f (Q 1)) (f (N 1)) = S.one := by rw [images_commute S f hf]; exact nq
  exact ⟨S.inv_unique pq qn, S.inv_unique np pq⟩

include hf h0 in
theorem unit_of_sign (s : Sign) : f (of s 1) = f (P 1) := by
  have ⟨h1, h2⟩ := units_agree S f hf h0
  cases s
  · rfl
  · exact h1.symm
  · exact (h1.trans h2).symm

include hf h0 in
/-- the image of +1 squares to the identity -/
theorem unit_sq : S.mul (f (P 1)) (f (P 1)) = S.one := by
  have ⟨h1, _⟩ := units_agree S f hf h0
  calc S.mul (f (P 1)) (f (P 1)) = S.mul (f (P 1)) (f (N 1)) := by rw [← h1]
    _ = f (P 1 ⊙ N 1) := (hf _ _).symm
    _ = S.one := h0

include hf h0 in
theorem image_of (s : Sign) (n : Nat) :
    f (of s n) = if n % 2 = 0 then S.one else f (P 1) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have : of s (n + 1) = of s n ⊙ of s 1 := (of_add s n 1).symm
    rw [this, hf, ih, unit_of_sign S f hf h0 s]
    have := Nat.mod_two_eq_zero_or_one n
    rcases this with h | h
    · rw [if_pos h, S.one_mul, if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), unit_sq S f hf h0]

include hf h0 in
/-- **The envelope theorem.** Any ⊙-respecting map into any monoid only sees
    the parity of the size. So the "associative shadow" of the integer Arms is ℤ/2. -/
theorem envelope (x : Arms) : f x = if x.mag % 2 = 0 then S.one else f (P 1) := by
  rw [← of_sgn_mag x]
  rw [image_of S f hf h0, mag_of]

end envelope

end Pleccative
