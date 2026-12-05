/-
  Exactly when do brackets matter?

  Answer: only when all three rays show up, and the middle number is too small
  to beat the outer two put together. Everything else is associative, because
  any two rays glued at zero are just the ordinary number line.
-/
import pleccative.normal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace pleccative.arms

theorem assoc_of (s t u : sign) (a b c : Nat) :
    (of s a ⊙ of t b) ⊙ of u c = of s a ⊙ (of t b ⊙ of u c) ↔
      ¬ (s ≠ t ∧ t ≠ u ∧ s ≠ u ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ b < a + c) := by
  by_cases hst : s = t
  · subst hst
    by_cases hsu : s = u
    · subst hsu; simp [comb_of, Nat.add_assoc]
    · have hus : u ≠ s := fun e => hsu e.symm
      simp only [comb_of, ite_comb, comb_ite, hsu, hus, if_true, if_false]
      simp only [ne_eq, not_true_eq_false, false_and, not_false_eq_true, iff_true]
      repeat' split
      all_goals simp only [of_eq_of, hsu, hus, true_and, false_and, and_false, or_false]
      all_goals omega
  · have hts : t ≠ s := fun e => hst e.symm
    by_cases htu : t = u
    · subst htu
      simp only [comb_of, ite_comb, comb_ite, hst, hts, if_true, if_false]
      simp only [ne_eq, not_true_eq_false, false_and, and_false, not_false_eq_true, iff_true]
      repeat' split
      all_goals simp only [of_eq_of, hst, hts, true_and, false_and, and_false, or_false]
      all_goals omega
    · have hut : u ≠ t := fun e => htu e.symm
      by_cases hsu : s = u
      · subst hsu
        simp only [comb_of, ite_comb, comb_ite, hst, hts, htu, hut, if_true, if_false]
        simp only [ne_eq, not_true_eq_false, false_and, and_false, not_false_eq_true, iff_true]
        repeat' split
        all_goals simp only [of_eq_of, hst, hts, true_and, false_and, and_false, or_false]
        all_goals omega
      · have hus : u ≠ s := fun e => hsu e.symm
        simp only [comb_of, ite_comb, comb_ite, hst, hts, htu, hut, hsu, hus, if_true, if_false]
        simp only [ne_eq, hst, htu, hsu, not_false_eq_true, true_and]
        repeat' split
        all_goals simp only [of_eq_of, hst, hts, htu, hut, hsu, hus, true_and, false_and,
          and_false, or_false]
        all_goals omega

/-- three nonzero numbers sitting on three different rays -/
def three_rays (x y z : arms) : Prop :=
  x.sgn ≠ y.sgn ∧ y.sgn ≠ z.sgn ∧ x.sgn ≠ z.sgn ∧ 0 < x.mag ∧ 0 < y.mag ∧ 0 < z.mag

/-- **The associator theorem.**
    `(x ⊙ y) ⊙ z` and `x ⊙ (y ⊙ z)` disagree exactly when x, y, z are on three
    different rays and the middle one is smaller than the outer two combined. -/
theorem assoc_iff (x y z : arms) :
    (x ⊙ y) ⊙ z = x ⊙ (y ⊙ z) ↔ ¬ (three_rays x y z ∧ y.mag < x.mag + z.mag) := by
  have h := assoc_of x.sgn y.sgn z.sgn x.mag y.mag z.mag
  simp only [of_sgn_mag] at h
  rw [h]
  simp only [three_rays, and_assoc]

/-- if at most two rays are involved, brackets never matter -/
theorem assoc_of_not_three {x y z : arms} (h : ¬ three_rays x y z) :
    (x ⊙ y) ⊙ z = x ⊙ (y ⊙ z) :=
  (assoc_iff x y z).2 (fun h' => h h'.1)

/-- a number lives on ray s or ray t (zero lives everywhere) -/
def on_two (s t : sign) (x : arms) : Prop := x = zero ∨ x.sgn = s ∨ x.sgn = t

/-- **Diassociativity**: inside any two rays, ⊙ is associative.
    (So anything built from just two numbers never depends on brackets.) -/
theorem assoc_on_two {s t : sign} {x y z : arms}
    (hx : on_two s t x) (hy : on_two s t y) (hz : on_two s t z) :
    (x ⊙ y) ⊙ z = x ⊙ (y ⊙ z) := by
  apply assoc_of_not_three
  intro ⟨h1, h2, h3, h4, h5, h6⟩
  have nz : ∀ w : arms, 0 < w.mag → w ≠ zero := by
    intro w hw e; subst e; simp [mag] at hw
  rcases hx with hx | hx | hx
  · exact nz x h4 hx
  all_goals rcases hy with hy | hy | hy
  all_goals first | exact nz y h5 hy | skip
  all_goals rcases hz with hz | hz | hz
  all_goals first | exact nz z h6 hz | skip
  all_goals simp_all

/-- the result of ⊙ is zero or sits on one of the two input rays -/
theorem comb_lands (x y : arms) :
    x ⊙ y = zero ∨ (x ⊙ y).sgn = x.sgn ∨ (x ⊙ y).sgn = y.sgn := by
  cases x with
  | zero => simp
  | ray s a =>
    cases y with
    | zero => simp
    | ray t b =>
      simp only [comb]
      (repeat' split) <;> simp [sgn]

/-- and two rays are closed under ⊙, so they really are a sub-thing -/
theorem on_two_comb {s t : sign} {x y : arms} (hx : on_two s t x) (hy : on_two s t y) :
    on_two s t (x ⊙ y) := by
  rcases hx with rfl | hx' | hx'
  · simpa using hy
  all_goals rcases hy with rfl | hy' | hy'
  all_goals first | (simp only [comb_zero]; unfold on_two; simp_all) | skip
  all_goals rcases comb_lands x y with h | h | h
  all_goals unfold on_two; simp_all

/-! ### Two rays are a copy of ℤ

`line s t` reads ray s as positive and ray t as negative. On those two rays
it turns ⊙ into ordinary integer addition, and it's one-to-one. -/

def line (s t : sign) (x : arms) : Int :=
  if x.sgn = s then (x.mag : Int) else if x.sgn = t then -(x.mag : Int) else 0

theorem line_of (s t u : sign) (m : Nat) :
    line s t (of u m) = if u = s then (m : Int) else if u = t then -(m : Int) else 0 := by
  cases m <;> simp [line, of, sgn, mag]

theorem line_comb {s t : sign} (hst : s ≠ t) {u v : sign}
    (hu : u = s ∨ u = t) (hv : v = s ∨ v = t) (m n : Nat) :
    line s t (of u m ⊙ of v n) = line s t (of u m) + line s t (of v n) := by
  have hts : t ≠ s := fun e => hst e.symm
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp only [comb_of, hst, hts, if_true, if_false] <;>
    (repeat' split) <;>
    simp only [line_of, hst, hts, if_true, if_false] <;>
    omega

/-- `line s t` is one-to-one on the two rays -/
theorem line_inj {s t : sign} (hst : s ≠ t) {u v : sign}
    (hu : u = s ∨ u = t) (hv : v = s ∨ v = t) (m n : Nat)
    (h : line s t (of u m) = line s t (of v n)) : of u m = of v n := by
  have hts : t ≠ s := fun e => hst e.symm
  rw [of_eq_of]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp only [line_of, hst, hts, if_true, if_false] at h <;> (try simp) <;> omega

end pleccative.arms
