/-
  Where bracketings land.

  * `three_on_sphere`: three numbers on three different rays (some order of
    +a, −b, |c). Both bracketings, in every order, land exactly on the boundary of
    the hypersum ball (distance = radius from Balance). For n = 3 there's nothing in between: an answer is
    either the center (when a ray is missing, radius 0) or on the sphere.
  * `stationary_rate`: the algebra behind the fold's stationary law. Fold a long
    random list left to right (signs uniform over k rays, sizes Exp(1)). The running
    total's size settles to Exp(λ) with λ = (k − 2)/k: Exp(1/3) for pleccatives,
    mean 3. For k = 2 (ordinary ±) λ = 0, which is the ordinary random walk that never
    settles. The density computation is in docs/hyperaddition/random_bracketings.md.
    Lean checks the two coefficient equations; python, sympy and pari check the
    integrals and simulate.
-/
import pleccative_real.hyper

set_option linter.unusedVariables false

namespace pleccative_real
open pleccative (sign)

theorem tdist_of_of (s t : sign) (x y : ℝ) :
    tdist (of s x) (of t y) =
      if x = 0 then |x - y| else if y = 0 then |x - y| else if s = t then |x - y| else x + y := by
  unfold tdist of
  by_cases h1 : x = 0 <;> by_cases h2 : y = 0 <;> simp [h1, h2]

set_option maxHeartbeats 8000000 in
theorem sphere_pa_nb_qc {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tdist ((of .pos a ⊙ of .neg b) ⊙ of .plec c) (balance ⟨a, b, c⟩) = min a (min b c) := by
  unfold balance; dsimp only
  simp only [min_def]
  split_ifs <;> rw [comb_of _ _ (by linarith) (by linarith)] <;> simp only [reduceCtorEq, if_false] <;>
    (try split_ifs) <;> rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [tdist_of_of] <;> simp only [reduceCtorEq, if_true] <;> (try split_ifs) <;>
    (try rw [abs_eq_max_neg]) <;> (try simp only [max_def]) <;>
    (try split_ifs) <;> first | contradiction | linarith

set_option maxHeartbeats 8000000 in
theorem sphere_pa_qc_nb {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tdist ((of .pos a ⊙ of .plec c) ⊙ of .neg b) (balance ⟨a, b, c⟩) = min a (min b c) := by
  unfold balance; dsimp only
  simp only [min_def]
  split_ifs <;> rw [comb_of _ _ (by linarith) (by linarith)] <;> simp only [reduceCtorEq, if_false] <;>
    (try split_ifs) <;> rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [tdist_of_of] <;> simp only [reduceCtorEq, if_true] <;> (try split_ifs) <;>
    (try rw [abs_eq_max_neg]) <;> (try simp only [max_def]) <;>
    (try split_ifs) <;> first | contradiction | linarith

set_option maxHeartbeats 8000000 in
theorem sphere_nb_pa_qc {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tdist ((of .neg b ⊙ of .pos a) ⊙ of .plec c) (balance ⟨a, b, c⟩) = min a (min b c) := by
  unfold balance; dsimp only
  simp only [min_def]
  split_ifs <;> rw [comb_of _ _ (by linarith) (by linarith)] <;> simp only [reduceCtorEq, if_false] <;>
    (try split_ifs) <;> rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [tdist_of_of] <;> simp only [reduceCtorEq, if_true] <;> (try split_ifs) <;>
    (try rw [abs_eq_max_neg]) <;> (try simp only [max_def]) <;>
    (try split_ifs) <;> first | contradiction | linarith

set_option maxHeartbeats 8000000 in
theorem sphere_nb_qc_pa {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tdist ((of .neg b ⊙ of .plec c) ⊙ of .pos a) (balance ⟨a, b, c⟩) = min a (min b c) := by
  unfold balance; dsimp only
  simp only [min_def]
  split_ifs <;> rw [comb_of _ _ (by linarith) (by linarith)] <;> simp only [reduceCtorEq, if_false] <;>
    (try split_ifs) <;> rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [tdist_of_of] <;> simp only [reduceCtorEq, if_true] <;> (try split_ifs) <;>
    (try rw [abs_eq_max_neg]) <;> (try simp only [max_def]) <;>
    (try split_ifs) <;> first | contradiction | linarith

set_option maxHeartbeats 8000000 in
theorem sphere_qc_pa_nb {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tdist ((of .plec c ⊙ of .pos a) ⊙ of .neg b) (balance ⟨a, b, c⟩) = min a (min b c) := by
  unfold balance; dsimp only
  simp only [min_def]
  split_ifs <;> rw [comb_of _ _ (by linarith) (by linarith)] <;> simp only [reduceCtorEq, if_false] <;>
    (try split_ifs) <;> rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [tdist_of_of] <;> simp only [reduceCtorEq, if_true] <;> (try split_ifs) <;>
    (try rw [abs_eq_max_neg]) <;> (try simp only [max_def]) <;>
    (try split_ifs) <;> first | contradiction | linarith

set_option maxHeartbeats 8000000 in
theorem sphere_qc_nb_pa {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tdist ((of .plec c ⊙ of .neg b) ⊙ of .pos a) (balance ⟨a, b, c⟩) = min a (min b c) := by
  unfold balance; dsimp only
  simp only [min_def]
  split_ifs <;> rw [comb_of _ _ (by linarith) (by linarith)] <;> simp only [reduceCtorEq, if_false] <;>
    (try split_ifs) <;> rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [comb_of _ _ (by linarith) (by linarith)] <;>
    simp only [reduceCtorEq, if_false] <;> (try split_ifs) <;>
    rw [tdist_of_of] <;> simp only [reduceCtorEq, if_true] <;> (try split_ifs) <;>
    (try rw [abs_eq_max_neg]) <;> (try simp only [max_def]) <;>
    (try split_ifs) <;> first | contradiction | linarith


/-- the six orders of +a, −b, |c -/
def ordering (a b c : ℝ) (x y z : num) : Prop :=
  (x = of .pos a ∧ y = of .neg b ∧ z = of .plec c) ∨ (x = of .pos a ∧ y = of .plec c ∧ z = of .neg b) ∨
  (x = of .neg b ∧ y = of .pos a ∧ z = of .plec c) ∨ (x = of .neg b ∧ y = of .plec c ∧ z = of .pos a) ∨
  (x = of .plec c ∧ y = of .pos a ∧ z = of .neg b) ∨ (x = of .plec c ∧ y = of .neg b ∧ z = of .pos a)

/-- **Three numbers on three rays always land on the sphere.** One number on each ray
    is always some order of +a, −b, |c. Both bracketings of every order land at
    distance exactly min(a, b, c) from Balance. -/
theorem three_on_sphere {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {x y z : num}
    (h : ordering a b c x y z) :
    tdist ((x ⊙ y) ⊙ z) (balance ⟨a, b, c⟩) = min a (min b c) ∧
    tdist (x ⊙ (y ⊙ z)) (balance ⟨a, b, c⟩) = min a (min b c) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨sphere_pa_nb_qc ha hb hc, by rw [comb_comm]; exact sphere_nb_qc_pa ha hb hc⟩
  · exact ⟨sphere_pa_qc_nb ha hb hc, by rw [comb_comm]; exact sphere_qc_nb_pa ha hb hc⟩
  · exact ⟨sphere_nb_pa_qc ha hb hc, by rw [comb_comm]; exact sphere_pa_qc_nb ha hb hc⟩
  · exact ⟨sphere_nb_qc_pa ha hb hc, by rw [comb_comm]; exact sphere_qc_pa_nb ha hb hc⟩
  · exact ⟨sphere_qc_pa_nb ha hb hc, by rw [comb_comm]; exact sphere_pa_nb_qc ha hb hc⟩
  · exact ⟨sphere_qc_nb_pa ha hb hc, by rw [comb_comm]; exact sphere_nb_pa_qc ha hb hc⟩

/-- **the stationary rate.** With λ = (k − 2)/k, the exponential density λe^(−λx) is
    carried to itself by one fold step: the e^(−x) parts cancel and the e^(−λx) parts
    add back up to λ. (Same-ray step: probability 1/k, contributes λ/(1−λ)·(e^(−λx) − e^(−x)).
    Other-ray step: probability (k−1)/k, contributes λ/(1+λ)·(e^(−λx) + e^(−x)).) -/
theorem stationary_rate (k l : ℝ) (hk : 3 ≤ k) (hl : l = (k - 2) / k) :
    -(1 / k) * (l / (1 - l)) + ((k - 1) / k) * (l / (1 + l)) = 0 ∧
    (1 / k) * (l / (1 - l)) + ((k - 1) / k) * (l / (1 + l)) = l := by
  have hk0 : k ≠ 0 := by linarith
  have h1 : 1 - l = 2 / k := by rw [hl]; field_simp; ring
  have h2 : 1 + l = (2 * k - 2) / k := by rw [hl]; field_simp; ring
  have hk1 : 2 * k - 2 ≠ 0 := by linarith
  have hk2 : k - 1 ≠ 0 := by linarith
  rw [h1, h2, hl]
  constructor <;> field_simp <;> ring

/-- pleccatives: rate 1/3, so the running total has mean size 3 -/
example : ((3 : ℝ) - 2) / 3 = 1 / 3 := by norm_num

end pleccative_real
