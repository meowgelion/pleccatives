/-
  The fixed model I with real sizes.

  A pile is reported as (Balance, i·radius), where radius is the smallest total:
  the part that cancelled three ways and could have gone anywhere. Over the
  integers this was proved in `pleccative.models.model_fixes`. Here sizes are
  real, so scaling works by any k > 0, not just whole numbers.
-/
import pleccative_real.hyper

set_option linter.unusedVariables false

namespace pleccative_real
open pleccative (sign)

noncomputable def radius (p : pile) : ℝ := min p.pos (min p.neg p.plec)

/-- the completed model I: (Balance, i·radius) -/
noncomputable def icomb (p : pile) : num × ℝ := (balance p, radius p)

/-- the stipulation: +r, −r, |r together give i·r, nothing on the arms -/
theorem i_stipulation {r : ℝ} (hr : 0 ≤ r) : icomb ⟨r, r, r⟩ = (zero, r) := by
  simp only [icomb, balance, radius, min_self, sub_self, of_zero]
  rw [comb_zero valid_zero, comb_zero valid_zero]

/-- with a sign missing it's ordinary addition, no i part -/
theorem i_two_signs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    icomb ⟨a, b, 0⟩ = (of .pos a ⊙ of .neg b, 0) := by
  have hm : min a (min b 0) = 0 := by
    rw [min_eq_right hb, min_eq_right ha]
  simp only [icomb, balance, radius, hm, sub_zero, of_zero]
  rw [comb_zero (valid_comb (valid_of _ ha) (valid_of _ hb))]

/-! ### scaling by any positive real -/

noncomputable def scale (k : ℝ) (x : num) : num := of x.1 (k * x.2)

theorem scale_of (k : ℝ) (s : sign) (r : ℝ) : scale k (of s r) = of s (k * r) := by
  unfold scale of
  by_cases h : r = 0 <;> simp [h]

theorem comb_scale_of {k : ℝ} (hk : 0 < k) (s t : sign) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    of s (k * a) ⊙ of t (k * b) = scale k (of s a ⊙ of t b) := by
  rw [comb_of _ _ (by positivity) (by positivity), comb_of _ _ ha hb]
  have key : k * b ≤ k * a ↔ b ≤ a := mul_le_mul_iff_of_pos_left hk
  split_ifs with h1 h2 h3 h3 <;> rw [scale_of] <;> first | (congr 1; ring) | (exfalso; tauto)

theorem comb_scale {k : ℝ} (hk : 0 < k) {x y : num} (hx : valid x) (hy : valid y) :
    scale k x ⊙ scale k y = scale k (x ⊙ y) := by
  rw [← eq_of_valid hx, ← eq_of_valid hy, scale_of, scale_of, comb_scale_of hk _ _ hx.1 hy.1]

/-- **Scaling a pile by any k > 0 scales both parts of the answer.** -/
theorem i_scale {k : ℝ} (hk : 0 < k) (p : pile) (hp : p.ok) :
    icomb ⟨k * p.pos, k * p.neg, k * p.plec⟩ = (scale k (balance p), k * radius p) := by
  obtain ⟨hP, hN, hQ⟩ := hp
  simp only [icomb, radius, balance]
  have hm : min (k * p.pos) (min (k * p.neg) (k * p.plec)) = k * min p.pos (min p.neg p.plec) := by
    rw [mul_min_of_nonneg _ _ hk.le, mul_min_of_nonneg _ _ hk.le]
  rw [hm]
  set m := min p.pos (min p.neg p.plec) with hmdef
  have h1 : m ≤ p.pos := min_le_left _ _
  have h2 : m ≤ p.neg := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : m ≤ p.plec := (min_le_right _ _).trans (min_le_right _ _)
  refine Prod.ext ?_ rfl
  simp only
  rw [show k * p.pos - k * m = k * (p.pos - m) by ring, show k * p.neg - k * m = k * (p.neg - m) by ring,
    show k * p.plec - k * m = k * (p.plec - m) by ring]
  rw [comb_scale_of hk _ _ (by linarith) (by linarith), ← scale_of k .plec,
    comb_scale hk (valid_comb (valid_of _ (by linarith)) (valid_of _ (by linarith)))
      (valid_of _ (by linarith))]

/-! ### rotating the rays -/

/-- multiplying by |1 turns + into |, | into −, − into + -/
def rs : sign → sign
  | .pos => .plec
  | .plec => .neg
  | .neg => .pos

theorem rs_eq_rs (s t : sign) : rs s = rs t ↔ s = t := by cases s <;> cases t <;> decide

noncomputable def rot (x : num) : num := of (rs x.1) x.2

theorem rot_of (s : sign) (r : ℝ) : rot (of s r) = of (rs s) r := by
  unfold rot of; by_cases h : r = 0 <;> simp [h]

theorem rot_comb {x y : num} (hx : valid x) (hy : valid y) : rot (x ⊙ y) = rot x ⊙ rot y := by
  rw [← eq_of_valid hx, ← eq_of_valid hy, rot_of, rot_of, comb_of _ _ hx.1 hy.1,
    comb_of _ _ hx.1 hy.1]
  simp only [rs_eq_rs]
  split_ifs <;> rw [rot_of]

/-- when one of three sizes is 0, the order doesn't matter -/
theorem three_with_zero {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a = 0 ∨ b = 0 ∨ c = 0) :
    (of .pos a ⊙ of .neg b) ⊙ of .plec c = (of .plec c ⊙ of .pos a) ⊙ of .neg b := by
  have hassoc := (assoc_of .plec .pos .neg hc ha hb).2 (by
    rintro ⟨-, -, -, h1, h2, h3, -⟩
    rcases h with h | h | h <;> linarith)
  rw [hassoc, comb_comm]

/-- **Rotating the pile rotates the answer** (the i part doesn't move). -/
theorem i_rotate (p : pile) (hp : p.ok) :
    icomb ⟨p.neg, p.plec, p.pos⟩ = (rot (balance p), radius p) := by
  obtain ⟨hP, hN, hQ⟩ := hp
  have hm : min p.neg (min p.plec p.pos) = min p.pos (min p.neg p.plec) := by
    rw [min_comm p.plec p.pos, min_left_comm]
  set m := min p.pos (min p.neg p.plec) with hmdef
  have h1 : m ≤ p.pos := min_le_left _ _
  have h2 : m ≤ p.neg := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : m ≤ p.plec := (min_le_right _ _).trans (min_le_right _ _)
  have hz : p.pos - m = 0 ∨ p.neg - m = 0 ∨ p.plec - m = 0 := by
    rcases min_choice p.pos (min p.neg p.plec) with h | h
    · left; rw [hmdef, h]; ring
    · rcases min_choice p.neg p.plec with h' | h'
      · right; left; rw [hmdef, h, h']; ring
      · right; right; rw [hmdef, h, h']; ring
  simp only [icomb, radius, balance]
  rw [hm, ← hmdef]
  refine Prod.ext ?_ rfl
  simp only
  rw [rot_comb (valid_comb (valid_of _ (by linarith)) (valid_of _ (by linarith)))
      (valid_of _ (by linarith)),
    rot_comb (valid_of _ (by linarith)) (valid_of _ (by linarith)), rot_of, rot_of, rot_of]
  simp only [rs]
  exact three_with_zero (by linarith) (by linarith) (by linarith) (by tauto)

end pleccative_real
