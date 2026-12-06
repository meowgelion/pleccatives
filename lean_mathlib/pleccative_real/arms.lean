/-
  The arms with real sizes.

  Same three rays as `pleccative.basic`, but a size can be any real number ≥ 0.
  A number is a pair (sign, size). Only pairs in normal form count (`valid`):
  `of s 0` is always (+, 0), so there's still exactly one zero.

  The integer files use `omega`. Here the arithmetic is over ℝ, so it's
  `linarith`, and `grind` does the case splits.
-/
import Mathlib
import pleccative.basic

namespace pleccative_real
open pleccative (sign)

abbrev num := sign × ℝ

/-- build a number; size 0 always means the one zero -/
noncomputable def of (s : sign) (a : ℝ) : num := if a = 0 then (.pos, 0) else (s, a)

abbrev zero : num := (.pos, 0)

/-- a pair is a number on the arms when it's in normal form -/
def valid (x : num) : Prop := 0 ≤ x.2 ∧ (x.2 = 0 → x.1 = .pos)

/-- the arms combination, same rule as the integer one -/
noncomputable def comb (x y : num) : num :=
  if x.1 = y.1 then of x.1 (x.2 + y.2)
  else if y.2 < x.2 then of x.1 (x.2 - y.2)
  else if x.2 < y.2 then of y.1 (y.2 - x.2)
  else zero

infixl:65 " ⊙ " => comb

@[simp] theorem of_zero (s : sign) : of s 0 = zero := by simp [of]

theorem of_pos {s : sign} {a : ℝ} (h : a ≠ 0) : of s a = (s, a) := by simp [of, h]

@[simp] theorem of_snd (s : sign) (a : ℝ) : (of s a).2 = a := by
  unfold of; split_ifs with h <;> simp [h]

theorem valid_of (s : sign) {a : ℝ} (ha : 0 ≤ a) : valid (of s a) := by
  unfold valid of; split_ifs with h <;> simp_all

theorem valid_zero : valid zero := ⟨le_rfl, fun _ => rfl⟩

theorem eq_of_valid {x : num} (hx : valid x) : of x.1 x.2 = x := by
  obtain ⟨s, a⟩ := x
  by_cases h : a = 0
  · simp only at h; subst h
    have : s = .pos := hx.2 rfl
    subst this; simp
  · exact of_pos h

/-- two `of`s are equal iff the sizes match and (size 0 or same sign) -/
theorem of_eq_of {s t : sign} {a b : ℝ} :
    of s a = of t b ↔ a = b ∧ (a = 0 ∨ s = t) := by
  unfold of
  split_ifs with ha hb hb <;> simp only [Prod.ext_iff] <;> constructor <;> intro h
  all_goals (try obtain ⟨h1, h2⟩ := h) <;> (try subst_vars) <;> simp_all

/-- the combination in closed form -/
theorem comb_of (s t : sign) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    of s a ⊙ of t b =
      if s = t then of s (a + b) else if b ≤ a then of s (a - b) else of t (b - a) := by
  unfold comb of
  grind

theorem comb_comm (x y : num) : x ⊙ y = y ⊙ x := by
  unfold comb
  by_cases h : x.1 = y.1
  · simp [h, add_comm]
  · have h' : y.1 ≠ x.1 := fun e => h e.symm
    simp only [h, h', if_false]
    rcases lt_trichotomy x.2 y.2 with l | l | l
    · simp [l, not_lt.2 l.le]
    · simp [l]
    · simp [l, not_lt.2 l.le]

theorem zero_comb {x : num} (hx : valid x) : zero ⊙ x = x := by
  rw [← eq_of_valid hx, ← of_zero sign.pos, comb_of _ _ le_rfl hx.1]
  have h0 := hx.1
  split_ifs with h1 h2
  · simp [h1]
  · rw [le_antisymm h2 h0]; simp
  · simp

theorem comb_zero {x : num} (hx : valid x) : x ⊙ zero = x := by
  rw [comb_comm, zero_comb hx]

theorem valid_comb {x y : num} (hx : valid x) (hy : valid y) : valid (x ⊙ y) := by
  rw [← eq_of_valid hx, ← eq_of_valid hy, comb_of _ _ hx.1 hy.1]
  have := hx.1; have := hy.1
  split_ifs
  · exact valid_of _ (by linarith)
  · exact valid_of _ (by linarith)
  · exact valid_of _ (by linarith)

/-- same ray: sizes add -/
theorem of_add (s : sign) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    of s a ⊙ of s b = of s (a + b) := by
  rw [comb_of s s ha hb]; simp

/-- opposite rays, same size: they cancel -/
theorem of_cancel {s t : sign} (h : s ≠ t) {a : ℝ} (ha : 0 ≤ a) : of s a ⊙ of t a = zero := by
  rw [comb_of s t ha ha]; simp [h]

/-- the compendium's counterexample, now with sizes 1/2 -/
theorem not_assoc_half :
    (of .pos (1/2) ⊙ of .neg (1/2)) ⊙ of .plec (1/2) ≠
      of .pos (1/2) ⊙ (of .neg (1/2) ⊙ of .plec (1/2)) := by
  rw [of_cancel (by decide) (by norm_num), of_cancel (by decide) (by norm_num),
    zero_comb (valid_of _ (by norm_num)), comb_zero (valid_of _ (by norm_num)), Ne, of_eq_of]
  norm_num
  decide

/-! ### the associator theorem over the reals -/

set_option maxHeartbeats 4000000 in
/-- **The associator theorem, real sizes.** Brackets matter exactly when all three
    numbers are nonzero, sit on three different rays, and the middle size is smaller
    than the outer two combined. Word for word `pleccative.arms.assoc_of`. -/
theorem assoc_of (s t u : sign) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (of s a ⊙ of t b) ⊙ of u c = of s a ⊙ (of t b ⊙ of u c) ↔
      ¬ (s ≠ t ∧ t ≠ u ∧ s ≠ u ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ b < a + c) := by
  rw [comb_of t u hb hc, comb_of s t ha hb]
  cases s <;> cases t <;> cases u <;> simp only [reduceCtorEq, if_true, if_false] <;>
    (try split_ifs) <;> rw [comb_of, comb_of] <;> first | linarith | grind [of_eq_of]

/-- three nonzero numbers on three different rays -/
def three_rays (x y z : num) : Prop :=
  x.1 ≠ y.1 ∧ y.1 ≠ z.1 ∧ x.1 ≠ z.1 ∧ 0 < x.2 ∧ 0 < y.2 ∧ 0 < z.2

/-- the associator theorem for any three numbers -/
theorem assoc_iff {x y z : num} (hx : valid x) (hy : valid y) (hz : valid z) :
    (x ⊙ y) ⊙ z = x ⊙ (y ⊙ z) ↔ ¬ (three_rays x y z ∧ y.2 < x.2 + z.2) := by
  have h := assoc_of x.1 y.1 z.1 hx.1 hy.1 hz.1
  rw [eq_of_valid hx, eq_of_valid hy, eq_of_valid hz] at h
  rw [h]; simp only [three_rays, and_assoc]

/-- the associator is never "a little bit off": when it fails, the two answers
    are on different rays or have different sizes, never both equal -/
example : ¬ ((of .pos 1 ⊙ of .neg 1) ⊙ of .plec 1 = of .pos 1 ⊙ (of .neg 1 ⊙ of .plec 1)) := by
  rw [assoc_of _ _ _ zero_le_one zero_le_one zero_le_one]; norm_num; decide

/-! ### no associative shadow at all

Over the integers, any ⊙-respecting map into a monoid only sees parity
(`pleccative.envelope`). Over the reals you can always halve, so even parity is
gone: the map sees nothing. -/

section envelope

variable {M : Type*} [Monoid M] (f : num → M)
  (hf : ∀ x y, valid x → valid y → f (x ⊙ y) = f x * f y) (h0 : f zero = 1)

include hf h0 in
/-- **The real envelope theorem.** Every ⊙-respecting map from the real arms into
    any monoid is constant. So no associative "shadow" of real pleccative
    addition remembers anything. -/
theorem envelope_trivial {x : num} (hx : valid x) : f x = 1 := by
  rw [← eq_of_valid hx]
  generalize x.1 = s
  have ha := hx.1
  generalize x.2 = a at ha
  -- the three signs at size a: each pair multiplies to 1, so they're all equal
  have key : ∀ (s t : sign), s ≠ t → f (of s a) * f (of t a) = 1 := by
    intro s t hst
    rw [← hf _ _ (valid_of s ha) (valid_of t ha), of_cancel hst ha, h0]
  have comm : ∀ (s t : sign), f (of s a) * f (of t a) = f (of t a) * f (of s a) := by
    intro s t
    rw [← hf _ _ (valid_of s ha) (valid_of t ha), ← hf _ _ (valid_of t ha) (valid_of s ha),
      comb_comm]
  -- inverses in a monoid are unique
  have uniq : ∀ {p q n : M}, q * p = 1 → p * n = 1 → q = n := by
    intro p q n h1 h2
    calc q = q * (p * n) := by rw [h2, mul_one]
      _ = (q * p) * n := (mul_assoc _ _ _).symm
      _ = n := by rw [h1, one_mul]
  have e1 : f (of .neg a) = f (of .plec a) :=
    uniq (by rw [comm]; exact key _ _ (by decide)) (key .pos .plec (by decide))
  have e2 : f (of .pos a) = f (of .plec a) :=
    uniq (key .pos .neg (by decide)) (key .neg .plec (by decide))
  have all_eq : ∀ s : sign, f (of s a) = f (of .pos a) := by
    intro s; cases s
    · rfl
    · rw [e1, e2]
    · rw [e2]
  -- each one squares to 1
  have sq : ∀ b : ℝ, 0 ≤ b → f (of .pos b) * f (of .pos b) = 1 := by
    intro b hb
    have := key .pos .neg (by decide)
    have kb : f (of .pos b) * f (of .neg b) = 1 := by
      rw [← hf _ _ (valid_of _ hb) (valid_of _ hb), of_cancel (by decide) hb, h0]
    have e1b : f (of .neg b) = f (of .plec b) := by
      have k1 : f (of .neg b) * f (of .pos b) = 1 := by
        rw [← hf _ _ (valid_of _ hb) (valid_of _ hb), of_cancel (by decide) hb, h0]
      have k2 : f (of .pos b) * f (of .plec b) = 1 := by
        rw [← hf _ _ (valid_of _ hb) (valid_of _ hb), of_cancel (by decide) hb, h0]
      exact uniq k1 k2
    have e2b : f (of .pos b) = f (of .plec b) := by
      have k2 : f (of .neg b) * f (of .plec b) = 1 := by
        rw [← hf _ _ (valid_of _ hb) (valid_of _ hb), of_cancel (by decide) hb, h0]
      exact uniq kb k2
    calc f (of .pos b) * f (of .pos b) = f (of .pos b) * f (of .neg b) := by rw [e1b, e2b]
      _ = 1 := kb
  -- and each one is a square: of + a = of + (a/2) ⊙ of + (a/2)
  have half : f (of .pos a) = 1 := by
    have h2 : of .pos a = of .pos (a / 2) ⊙ of .pos (a / 2) := by
      rw [of_add _ (by linarith) (by linarith)]; ring_nf
    rw [h2, hf _ _ (valid_of _ (by linarith)) (valid_of _ (by linarith)), sq _ (by linarith)]
  rw [all_eq, half]

end envelope

/-- the real version of the no-go: no associative operation with zero as identity
    lets +1 cancel against both −1 and |1 -/
theorem no_assoc_addition :
    ¬ ∃ (op : num → num → num), (∀ x y z, op (op x y) z = op x (op y z)) ∧
      (∀ x, op zero x = x) ∧ (∀ x, op x zero = x) ∧
      op (of .plec 1) (of .pos 1) = zero ∧ op (of .pos 1) (of .neg 1) = zero := by
  rintro ⟨op, hassoc, hl, hr, h1, h2⟩
  have : of .plec 1 = of .neg 1 := by
    calc of .plec 1 = op (of .plec 1) zero := (hr _).symm
      _ = op (of .plec 1) (op (of .pos 1) (of .neg 1)) := by rw [h2]
      _ = op (op (of .plec 1) (of .pos 1)) (of .neg 1) := (hassoc _ _ _).symm
      _ = of .neg 1 := by rw [h1, hl]
  rw [of_eq_of] at this
  norm_num at this
  exact absurd this (by decide)

end pleccative_real
