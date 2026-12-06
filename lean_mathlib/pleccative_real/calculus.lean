/-
  Calculus on the arms (compendium Q001–Q005, open question 5).

  An arms-valued function f on [a, b] is three functions g₊, g₋, g| ≥ 0, at most one of
  them nonzero at each point (f(x) sits on one ray). It's continuous in the tripod's
  tree metric exactly when the three parts are continuous.

  Integrate by putting every slice f(x)·dx on one pile. The totals are ∫g₊, ∫g₋, ∫g|,
  so the hypersum is the ball of radius min(∫g₊, ∫g₋, ∫g|) around Balance
  (`pleccative_real.hyper_ball`). The integral is set-valued, a ball.

  * `one_ray`: if f is continuous and never 0 on [a, b], it stays on a single ray.
    To change rays it would have to pass through 0.
  * `radius_zero`: so the ball has radius 0. The integral is one number, the ordinary
    integral along that ray. This answers open question 5 (yes).
  * `single_valued_iff`: in general the hypersum of a pile is a single point exactly
    when some total is 0, so an integral is single-valued iff f spends no mass on
    some ray.
-/
import pleccative_real.hyper

set_option linter.unusedVariables false

namespace pleccative_real
open pleccative (sign)
open Set

/-- **A continuous arms-valued function that never hits 0 stays on one ray.** -/
theorem one_ray {g₁ g₂ g₃ : ℝ → ℝ} (c₁ : Continuous g₁) (c₂ : Continuous g₂) (c₃ : Continuous g₃)
    (n₁ : ∀ x, 0 ≤ g₁ x) (n₂ : ∀ x, 0 ≤ g₂ x) (n₃ : ∀ x, 0 ≤ g₃ x)
    (d₁₂ : ∀ x, g₁ x * g₂ x = 0) (d₁₃ : ∀ x, g₁ x * g₃ x = 0) (d₂₃ : ∀ x, g₂ x * g₃ x = 0)
    {a b : ℝ} (hne : ∀ x ∈ Icc a b, 0 < g₁ x + g₂ x + g₃ x) :
    (∀ x ∈ Icc a b, g₂ x = 0 ∧ g₃ x = 0) ∨ (∀ x ∈ Icc a b, g₁ x = 0 ∧ g₃ x = 0) ∨
      (∀ x ∈ Icc a b, g₁ x = 0 ∧ g₂ x = 0) := by
  -- the three "on ray i" sets are open, disjoint and cover [a, b]
  set U₁ := g₁ ⁻¹' Ioi 0
  set U₂ := g₂ ⁻¹' Ioi 0
  set U₃ := g₃ ⁻¹' Ioi 0
  have o₁ : IsOpen U₁ := isOpen_Ioi.preimage c₁
  have o₂ : IsOpen U₂ := isOpen_Ioi.preimage c₂
  have o₃ : IsOpen U₃ := isOpen_Ioi.preimage c₃
  have disj : ∀ {g h : ℝ → ℝ}, (∀ x, g x * h x = 0) → Disjoint (g ⁻¹' Ioi 0) (h ⁻¹' Ioi 0) := by
    intro g h d
    rw [Set.disjoint_left]
    intro x hx hx'
    have := d x
    simp only [mem_preimage, mem_Ioi] at hx hx'
    exact (mul_pos hx hx').ne' this
  have cover : Icc a b ⊆ U₁ ∪ (U₂ ∪ U₃) := by
    intro x hx
    have h := hne x hx
    simp only [U₁, U₂, U₃, mem_union, mem_preimage, mem_Ioi]
    by_contra hc
    push_neg at hc
    have := hc.1; have := hc.2.1; have := hc.2.2
    linarith [n₁ x, n₂ x, n₃ x]
  have pc := isPreconnected_Icc (a := a) (b := b)
  have zero_off : ∀ {g : ℝ → ℝ}, (∀ x, 0 ≤ g x) → ∀ x, x ∉ g ⁻¹' Ioi 0 → g x = 0 := by
    intro g hg x hx
    simp only [mem_preimage, mem_Ioi, not_lt] at hx
    exact le_antisymm hx (hg x)
  rcases pc.subset_or_subset o₁ (o₂.union o₃)
      (by rw [Set.disjoint_union_right]; exact ⟨disj d₁₂, disj d₁₃⟩) cover with h | h
  · left
    intro x hx
    have hx1 := h hx
    exact ⟨zero_off n₂ x (fun h2 => (disj d₁₂).ne_of_mem hx1 h2 rfl),
      zero_off n₃ x (fun h3 => (disj d₁₃).ne_of_mem hx1 h3 rfl)⟩
  · have cover' : Icc a b ⊆ U₂ ∪ U₃ := h
    rcases pc.subset_or_subset o₂ o₃ (disj d₂₃) cover' with h' | h'
    · right; left
      intro x hx
      have hx2 := h' hx
      exact ⟨zero_off n₁ x (fun h1 => (disj d₁₂).ne_of_mem h1 hx2 rfl),
        zero_off n₃ x (fun h3 => (disj d₂₃).ne_of_mem hx2 h3 rfl)⟩
    · right; right
      intro x hx
      have hx3 := h' hx
      exact ⟨zero_off n₁ x (fun h1 => (disj d₁₃).ne_of_mem h1 hx3 rfl),
        zero_off n₂ x (fun h2 => (disj d₂₃).ne_of_mem h2 hx3 rfl)⟩

/-- the radius of the integral ball: the smallest ray integral -/
noncomputable def radius_int (g₁ g₂ g₃ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  min (∫ x in a..b, g₁ x) (min (∫ x in a..b, g₂ x) (∫ x in a..b, g₃ x))

theorem integral_zero_of_zero_on {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, g x = 0) : ∫ x in a..b, g x = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact h x hx

/-- **Open question 5, answered.** A continuous arms-valued function that never hits 0
    has a single-valued integral: the ball has radius 0. -/
theorem radius_zero {g₁ g₂ g₃ : ℝ → ℝ} (c₁ : Continuous g₁) (c₂ : Continuous g₂) (c₃ : Continuous g₃)
    (n₁ : ∀ x, 0 ≤ g₁ x) (n₂ : ∀ x, 0 ≤ g₂ x) (n₃ : ∀ x, 0 ≤ g₃ x)
    (d₁₂ : ∀ x, g₁ x * g₂ x = 0) (d₁₃ : ∀ x, g₁ x * g₃ x = 0) (d₂₃ : ∀ x, g₂ x * g₃ x = 0)
    {a b : ℝ} (hab : a ≤ b) (hne : ∀ x ∈ Icc a b, 0 < g₁ x + g₂ x + g₃ x) :
    radius_int g₁ g₂ g₃ a b = 0 := by
  have i₁ : 0 ≤ ∫ x in a..b, g₁ x := intervalIntegral.integral_nonneg hab (fun x _ => n₁ x)
  have i₂ : 0 ≤ ∫ x in a..b, g₂ x := intervalIntegral.integral_nonneg hab (fun x _ => n₂ x)
  have i₃ : 0 ≤ ∫ x in a..b, g₃ x := intervalIntegral.integral_nonneg hab (fun x _ => n₃ x)
  unfold radius_int
  rcases one_ray c₁ c₂ c₃ n₁ n₂ n₃ d₁₂ d₁₃ d₂₃ hne with h | h | h
  · rw [integral_zero_of_zero_on hab (fun x hx => (h x hx).1)]
    exact le_antisymm (min_le_of_right_le (min_le_left _ _)) (le_min i₁ (le_min le_rfl i₃))
  · rw [integral_zero_of_zero_on hab (fun x hx => (h x hx).1)]
    exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min i₂ i₃))
  · rw [integral_zero_of_zero_on hab (fun x hx => (h x hx).1)]
    exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min i₂ i₃))

theorem tdist_center_le_zero (s : sign) {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) :
    tdist (of s r) (of .pos b) ≤ 0 ↔ of s r = of .pos b := by
  rw [tdist_of, of_eq_of]
  split_ifs with hc
  · rw [abs_nonpos_iff, sub_eq_zero]
    constructor
    · intro e; refine ⟨e, ?_⟩
      rcases hc with hc | hc | hc
      · right; exact hc
      · left; exact hc
      · left; rw [e]; exact hc
    · exact fun h => h.1
  · push_neg at hc
    have : 0 < r := lt_of_le_of_ne hr (Ne.symm hc.2.1)
    constructor
    · intro h; linarith
    · rintro ⟨-, h | h⟩; exact absurd h hc.2.1; exact absurd h hc.1

/-- **A hypersum is one point exactly when a total is 0** (sorted so + ≥ − ≥ |). -/
theorem single_valued_iff (p : pile) (hp : p.ok) (h1 : p.plec ≤ p.neg) (h2 : p.neg ≤ p.pos) :
    (∀ s r, 0 ≤ r → (in_hyper p (of s r) ↔ of s r = of .pos (p.pos - p.neg))) ↔ p.plec = 0 := by
  constructor
  · intro h
    by_contra hq
    have qpos : 0 < p.plec := lt_of_le_of_ne hp.2.2 (Ne.symm hq)
    have hin := (hyper_ball p hp h1 h2 .pos (by linarith : (0 : ℝ) ≤ p.pos - p.neg + p.plec)).2 (by
      rw [tdist_of]; simp only [true_or, if_true]; rw [abs_le]; constructor <;> linarith)
    have := (h _ _ (by linarith)).1 hin
    rw [of_eq_of] at this
    linarith [this.1]
  · intro hq s r hr
    rw [hyper_ball p hp h1 h2 s hr, hq, tdist_center_le_zero s hr (by linarith)]

end pleccative_real
