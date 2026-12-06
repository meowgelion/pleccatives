/-
  Model K with real sizes: a pleccative hyperfield.

  K's addition (from the compendium):
    unequal sizes: the bigger one wins
    equal sizes, different rays: the third ray at that size
    equal sizes, same ray: 0 or anything strictly smaller, on any ray
  and multiplication: signs multiply cyclically, sizes multiply.

  The integer files could only check associativity for sizes ≤ 2 by brute
  force. Here it's proved for all real sizes, by showing both bracketings equal
  one symmetric three-term sum: take the biggest size m, add up the signs that
  reach m in F₄, and if they cancel you get "anything smaller than m".
-/
import pleccative_real.arms
import pleccative_real.signs
import pleccative_real.algebra

set_option linter.unusedVariables false

namespace pleccative_real
open pleccative (sign)

/-! ### the three-term sum -/

/-- the sign x contributes at level m: its sign if it reaches m, else nothing -/
noncomputable def topc (m : ℝ) (x : num) : f4 := if 0 < m ∧ x.2 = m then .e x.1 else .o

/-- what a sign-level total σ at top size m allows -/
def res : f4 → ℝ → num → Prop
  | .o, m, t => t.2 < m ∨ t = zero
  | .e s, m, t => t = (s, m)

/-- t is a possible value of x + y + z (any bracketing, as it turns out) -/
def k3 (x y z t : num) : Prop :=
  let m := max x.2 (max y.2 z.2)
  res (f4.add (topc m x) (f4.add (topc m y) (topc m z))) m t

/-- K's addition: t ∈ x ⊞ y -/
def k2 (x y t : num) : Prop := k3 x y zero t

theorem topc_zero (m : ℝ) : topc m zero = .o := by
  unfold topc; split_ifs with h
  · exact absurd h.2 (by simp only; exact fun e => (ne_of_lt h.1) e)
  · rfl

theorem topc_lt {m : ℝ} {x : num} (h : x.2 < m) : topc m x = .o := by
  unfold topc; rw [if_neg]; exact fun h' => (ne_of_lt h) h'.2

theorem topc_eq {x : num} (h : 0 < x.2) : topc x.2 x = .e x.1 := by
  unfold topc; rw [if_pos ⟨h, rfl⟩]

theorem k2_iff {x y t : num} (hy : valid y) :
    k2 x y t ↔ res (f4.add (topc (max x.2 y.2) x) (topc (max x.2 y.2) y)) (max x.2 y.2) t := by
  unfold k2 k3
  have : max y.2 (zero : num).2 = y.2 := max_eq_left hy.1
  simp only [this, topc_zero, f4.add_o]

theorem valid_pos {x : num} (hx : valid x) (h : x ≠ zero) : 0 < x.2 := by
  rcases eq_or_lt_of_le hx.1 with e | e
  · exfalso; apply h; obtain ⟨s, a⟩ := x; simp only at e; subst e
    have := hx.2 rfl; simp only at this; subst this; rfl
  · exact e

theorem eq_zero_of_size {x : num} (hx : valid x) (h : x.2 = 0) : x = zero := by
  obtain ⟨s, a⟩ := x; simp only at h; subst h; have := hx.2 rfl; simp only at this; subst this; rfl

theorem valid_ext {x y : num} (hx : valid x) (hy : valid y) (h2 : x.2 = y.2) (h1 : 0 < x.2 → x.1 = y.1) :
    x = y := by
  rcases eq_or_lt_of_le hx.1 with e | e
  · rw [eq_zero_of_size hx e.symm, eq_zero_of_size hy (h2 ▸ e.symm)]
  · exact Prod.ext (h1 e) h2

/-! ### the plain description of ⊞ -/

theorem k2_lt {x y t : num} (hx : valid x) (hy : valid y) (h : y.2 < x.2) : k2 x y t ↔ t = x := by
  rw [k2_iff hy, max_eq_left h.le, topc_eq (lt_of_le_of_lt hy.1 h), topc_lt h, f4.add_o]
  simp only [res]

theorem k2_comm (x y t : num) : k2 x y t ↔ k2 y x t := by
  unfold k2 k3
  dsimp only
  rw [max_left_comm]
  simp only [topc_zero, f4.add_o]
  rw [f4.add_comm]

theorem k2_gt {x y t : num} (hx : valid x) (hy : valid y) (h : x.2 < y.2) : k2 x y t ↔ t = y := by
  rw [k2_comm]; exact k2_lt hy hx h

theorem k2_same {x y t : num} (hy : valid y) (hpos : 0 < x.2) (h2 : x.2 = y.2) (h1 : x.1 = y.1) :
    k2 x y t ↔ t.2 < x.2 ∨ t = zero := by
  rw [k2_iff hy, ← h2, max_self, topc_eq hpos]
  have : topc x.2 y = .e x.1 := by unfold topc; rw [if_pos ⟨hpos, h2.symm⟩, h1]
  rw [this]; simp [f4.add, res]

theorem k2_diff {x y t : num} (hy : valid y) (hpos : 0 < x.2) (h2 : x.2 = y.2) (h1 : x.1 ≠ y.1) :
    k2 x y t ↔ t = (third x.1 y.1, x.2) := by
  rw [k2_iff hy, ← h2, max_self, topc_eq hpos]
  have : topc x.2 y = .e y.1 := by unfold topc; rw [if_pos ⟨hpos, h2.symm⟩]
  rw [this]; simp [f4.add, res, h1]

theorem k2_zero_zero (t : num) (ht : valid t) : k2 zero zero t ↔ t = zero := by
  rw [k2_iff valid_zero]
  simp only [max_self, topc_zero, f4.add_o, res]
  constructor
  · rintro (h | h)
    · exact absurd h (not_lt.2 ht.1)
    · exact h
  · exact Or.inr

theorem k2_zero_left {x t : num} (hx : valid x) (ht : valid t) : k2 zero x t ↔ t = x := by
  by_cases h : x = zero
  · subst h; exact k2_zero_zero t ht
  · exact k2_gt valid_zero hx (valid_pos hx h)

/-- every element of x ⊞ y has size at most the bigger of the two -/
theorem k2_size_le {x y t : num} (hx : valid x) (hy : valid y) (h : k2 x y t) :
    t.2 ≤ max x.2 y.2 := by
  rw [k2_iff hy] at h
  generalize f4.add _ _ = σ at h
  cases σ with
  | o => rcases h with h | h
         · exact h.le
         · rw [h]; exact le_max_of_le_left hx.1
  | e s => simp only [res] at h; rw [h]

/-! ### both bracketings are the three-term sum -/

/-- two signs at a level m ≥ their sizes: if m is bigger than both, nothing -/
theorem pair_at {x y : num} {m : ℝ} (hm : max x.2 y.2 ≤ m) :
    f4.add (topc m x) (topc m y) =
      if m = max x.2 y.2 then f4.add (topc (max x.2 y.2) x) (topc (max x.2 y.2) y) else .o := by
  split_ifs with h
  · rw [← h]
  · have hlt : max x.2 y.2 < m := lt_of_le_of_ne hm (Ne.symm h)
    rw [topc_lt (lt_of_le_of_lt (le_max_left _ _) hlt),
      topc_lt (lt_of_le_of_lt (le_max_right _ _) hlt)]; rfl

theorem topc_ne_o {m : ℝ} {x : num} (h : topc m x ≠ .o) : 0 < m ∧ x.2 = m := by
  unfold topc at h; split_ifs at h with h' ; exact h'; exact absurd rfl h

set_option maxHeartbeats 1000000 in
/-- **(x ⊞ y) ⊞ z is the three-term sum.** -/
theorem lhs_iff {x y z t : num} (hx : valid x) (hy : valid y) (hz : valid z) (ht : valid t) :
    (∃ v, valid v ∧ k2 x y v ∧ k2 v z t) ↔ k3 x y z t := by
  set m2 := max x.2 y.2 with hm2
  set σ2 := f4.add (topc m2 x) (topc m2 y) with hσ2
  have hm2nn : 0 ≤ m2 := le_max_of_le_left hx.1
  set m3 := max m2 z.2 with hm3
  have hm3nn : 0 ≤ m3 := le_max_of_le_left hm2nn
  have k3_eq : k3 x y z t ↔ res (f4.add (if m3 = m2 then σ2 else .o) (topc m3 z)) m3 t := by
    unfold k3
    dsimp only
    rw [← max_assoc, ← hm2, ← hm3, ← f4.add_assoc, pair_at (le_max_left _ _)]
  have v_iff : ∀ v, k2 x y v ↔ res σ2 m2 v := fun v => k2_iff hy
  rw [k3_eq]
  cases hσ : σ2 with
  | e s =>
    have hm2pos : 0 < m2 := by
      by_contra hc
      have : σ2 = .o := by
        rw [hσ2]; unfold topc; simp only [show ¬ (0 < m2) from hc, false_and, if_false]; rfl
      rw [this] at hσ; cases hσ
    have hv : valid ((s, m2) : num) := ⟨hm2pos.le, fun h => absurd h (ne_of_gt hm2pos)⟩
    have top_v : topc m3 ((s, m2) : num) = if m3 = m2 then f4.e s else .o := by
      split_ifs with h
      · rw [h]; unfold topc; rw [if_pos ⟨hm2pos, rfl⟩]
      · exact topc_lt (lt_of_le_of_ne (le_max_left _ _) (Ne.symm h))
    rw [← top_v]
    constructor
    · rintro ⟨v, -, h1, h2⟩
      rw [v_iff, hσ] at h1; simp only [res] at h1; subst h1
      exact (k2_iff hz).1 h2
    · intro h
      refine ⟨(s, m2), hv, by rw [v_iff, hσ]; rfl, (k2_iff hz).2 h⟩
  | o =>
    simp only [ite_self, f4.o_add]
    by_cases hm2z : m2 = 0
    · -- x = y = 0, so v = 0
      have hx0 : x = zero := eq_zero_of_size hx (le_antisymm (hm2z ▸ le_max_left _ _) hx.1)
      have hy0 : y = zero := eq_zero_of_size hy (le_antisymm (hm2z ▸ le_max_right _ _) hy.1)
      have hm3c : m3 = z.2 := by rw [hm3, hm2z]; exact max_eq_right hz.1
      constructor
      · rintro ⟨v, hv, h1, h2⟩
        rw [hx0, hy0, k2_zero_zero v hv] at h1; subst h1
        rw [k2_zero_left hz ht] at h2; rw [h2, hm3c]
        by_cases hz0 : z = zero
        · subst hz0; simp [topc_zero, res]
        · rw [topc_eq (valid_pos hz hz0)]; simp only [res]
      · intro h
        refine ⟨zero, valid_zero, by rw [hx0, hy0, k2_zero_zero _ valid_zero], ?_⟩
        rw [k2_zero_left hz ht]
        rw [hm3c] at h
        by_cases hz0 : z = zero
        · subst hz0; simp only [topc_zero, res] at h
          rcases h with h | h
          · exact absurd h (not_lt.2 ht.1)
          · rw [h]
        · rw [topc_eq (valid_pos hz hz0)] at h; simp only [res] at h; rw [h]
    · have hm2pos : 0 < m2 := lt_of_le_of_ne hm2nn (Ne.symm hm2z)
      have v_iff' : ∀ v, valid v → (k2 x y v ↔ v.2 < m2) := by
        intro v hv
        rw [v_iff, hσ]; simp only [res]
        constructor
        · rintro (h | h); exact h; rw [h]; exact hm2pos
        · exact Or.inl
      by_cases hc : m2 ≤ z.2
      · -- z is on top: everything collapses to z
        have hm3c : m3 = z.2 := max_eq_right hc
        have hzpos : 0 < z.2 := lt_of_lt_of_le hm2pos hc
        rw [hm3c, topc_eq hzpos]; simp only [res]
        have zz : ((z.1, z.2) : num) = z := rfl
        rw [zz]
        constructor
        · rintro ⟨v, hv, h1, h2⟩
          rw [v_iff' v hv] at h1
          exact (k2_gt hv hz (lt_of_lt_of_le h1 hc)).1 h2
        · intro h
          exact ⟨zero, valid_zero, (v_iff' _ valid_zero).2 hm2pos,
            (k2_gt valid_zero hz hzpos).2 h⟩
      · -- z is below: anything smaller than m2
        have hlt : z.2 < m2 := lt_of_not_ge hc
        have hm3c : m3 = m2 := max_eq_left hlt.le
        rw [hm3c, topc_lt hlt]; simp only [res]
        constructor
        · rintro ⟨v, hv, h1, h2⟩
          rw [v_iff' v hv] at h1
          exact Or.inl (lt_of_le_of_lt (k2_size_le hv hz h2) (max_lt h1 hlt))
        · intro h
          have htm : t.2 < m2 := by
            rcases h with h | h; exact h; rw [h]; exact hm2pos
          rcases lt_trichotomy z.2 t.2 with h1 | h1 | h1
          · -- v = t
            exact ⟨t, ht, (v_iff' t ht).2 htm, (k2_lt ht hz h1).2 rfl⟩
          · by_cases hzt : z = t
            · subst hzt
              exact ⟨zero, valid_zero, (v_iff' _ valid_zero).2 hm2pos,
                (k2_zero_left hz ht).2 rfl⟩
            · -- same size, different signs: v = (third, size)
              have hpos : 0 < z.2 := by
                rcases eq_or_lt_of_le hz.1 with e | e
                · exfalso; apply hzt
                  rw [eq_zero_of_size hz e.symm, eq_zero_of_size ht (h1 ▸ e.symm)]
                · exact e
              have hsgn : t.1 ≠ z.1 := fun e => hzt (valid_ext hz ht h1 (fun _ => e.symm))
              have hvv : valid ((third t.1 z.1, z.2) : num) :=
                ⟨hpos.le, fun e => absurd e (ne_of_gt hpos)⟩
              refine ⟨(third t.1 z.1, z.2), hvv, (v_iff' (third t.1 z.1, z.2) hvv).2 hlt, ?_⟩
              rw [k2_diff (x := (third t.1 z.1, z.2)) hz hpos rfl (third_ne_right hsgn)]
              simp only [third_third hsgn]
              exact Prod.ext rfl h1.symm
          · -- v = z
            have hpos : 0 < z.2 := lt_of_le_of_lt ht.1 h1
            refine ⟨z, hz, (v_iff' z hz).2 hlt, ?_⟩
            rw [k2_same hz hpos rfl rfl]; exact Or.inl h1

/-- the three-term sum doesn't care about order -/
theorem k3_rot (x y z t : num) : k3 x y z t ↔ k3 y z x t := by
  unfold k3; dsimp only
  rw [max_left_comm, max_comm x.2 z.2, f4.rot3]

/-- **K's addition is associative, for all real sizes.** -/
theorem k_assoc {x y z t : num} (hx : valid x) (hy : valid y) (hz : valid z) (ht : valid t) :
    (∃ v, valid v ∧ k2 x y v ∧ k2 v z t) ↔ (∃ v, valid v ∧ k2 y z v ∧ k2 x v t) := by
  rw [lhs_iff hx hy hz ht, k3_rot, ← lhs_iff hy hz hx ht]
  simp only [k2_comm _ x]

/-! ### negatives and reversibility (every element is its own negative) -/

theorem k_neg_iff {x y : num} (hx : valid x) (hy : valid y) : k2 x y zero ↔ y = x := by
  rcases lt_trichotomy y.2 x.2 with h | h | h
  · rw [k2_lt hx hy h]
    have hx0 : x ≠ zero := fun e => by rw [e] at h; exact absurd h (not_lt.2 hy.1)
    constructor
    · intro e; exact absurd e.symm hx0
    · intro e; rw [e] at h; exact absurd h (lt_irrefl _)
  · by_cases hx0 : x.2 = 0
    · rw [eq_zero_of_size hx hx0, eq_zero_of_size hy (h ▸ hx0), k2_zero_zero _ valid_zero]
    · have hpos : 0 < x.2 := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      by_cases hs : x.1 = y.1
      · rw [k2_same hy hpos h.symm hs]
        simp only [hpos, true_or, true_iff]
        exact valid_ext hy hx h (fun _ => hs.symm)
      · rw [k2_diff hy hpos h.symm hs]
        constructor
        · intro e; have := congrArg Prod.snd e; simp only at this; exact absurd this.symm hx0
        · intro e; rw [e] at hs; exact absurd rfl hs
  · rw [k2_gt hx hy h]
    have hy0 : y ≠ zero := fun e => by rw [e] at h; exact absurd h (not_lt.2 hx.1)
    constructor
    · intro e; exact absurd e.symm hy0
    · intro e; rw [e] at h; exact absurd h (lt_irrefl _)

theorem k_reversible {x y z : num} (hx : valid x) (hy : valid y) (hz : valid z)
    (h : k2 x y z) : k2 z x y := by
  rcases lt_trichotomy y.2 x.2 with c | c | c
  · rw [k2_lt hx hy c] at h; rw [h]
    rw [k2_same hx (lt_of_le_of_lt hy.1 c) rfl rfl]; exact Or.inl c
  · by_cases hx0 : x.2 = 0
    · have ex := eq_zero_of_size hx hx0
      have ey := eq_zero_of_size hy (c ▸ hx0)
      rw [ex, ey, k2_zero_zero _ hz] at h
      rw [h, ex, ey, k2_zero_zero _ valid_zero]
    · have hpos : 0 < x.2 := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      by_cases hs : x.1 = y.1
      · have hxy : y = x := valid_ext hy hx c (fun _ => hs.symm)
        rw [k2_same hy hpos c.symm hs] at h
        have hz2 : z.2 < x.2 := by rcases h with h | h; exact h; rw [h]; exact hpos
        rw [k2_gt hz hx hz2, hxy]
      · rw [k2_diff hy hpos c.symm hs] at h
        rw [h, k2_diff (x := (third x.1 y.1, x.2)) hx hpos rfl (third_ne_left hs),
          third_third_left hs]
        exact Prod.ext rfl c
  · rw [k2_gt hx hy c] at h; rw [h]
    exact (k2_lt hy hx c).2 rfl

/-! ### multiplication -/

/-- K's product: signs multiply cyclically, sizes multiply -/
noncomputable def kmul (x y : num) : num := of (smul x.1 y.1) (x.2 * y.2)

theorem kmul_of (s t : sign) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    kmul (of s a) (of t b) = of (smul s t) (a * b) := by
  unfold kmul
  by_cases ha0 : a = 0
  · subst ha0; simp
  by_cases hb0 : b = 0
  · subst hb0; simp
  rw [of_pos ha0, of_pos hb0]

theorem valid_kmul {x y : num} (hx : valid x) (hy : valid y) : valid (kmul x y) :=
  valid_of _ (mul_nonneg hx.1 hy.1)

theorem kmul_assoc {x y z : num} (hx : valid x) (hy : valid y) (hz : valid z) :
    kmul (kmul x y) z = kmul x (kmul y z) := by
  rw [← eq_of_valid hx, ← eq_of_valid hy, ← eq_of_valid hz, kmul_of _ _ hx.1 hy.1,
    kmul_of _ _ (mul_nonneg hx.1 hy.1) hz.1, kmul_of _ _ hy.1 hz.1,
    kmul_of _ _ hx.1 (mul_nonneg hy.1 hz.1), smul_assoc, mul_assoc]

theorem kmul_comm (x y : num) : kmul x y = kmul y x := by
  unfold kmul; rw [smul_comm, mul_comm]

theorem one_kmul {x : num} (hx : valid x) : kmul (of .pos 1) x = x := by
  rw [← eq_of_valid hx, kmul_of _ _ zero_le_one hx.1, smul_pos, one_mul]

theorem zero_kmul (x : num) : kmul zero x = zero := by
  unfold kmul; simp

/-- multiplying by a nonzero a scales sizes and rotates signs, which preserves ⊞ -/
theorem k_distrib {a x y t : num} (ha : valid a) (hx : valid x) (hy : valid y) (ht : valid t)
    (h : k2 x y t) : k2 (kmul a x) (kmul a y) (kmul a t) := by
  by_cases ha0 : a = zero
  · subst ha0; simp only [zero_kmul]; exact (k2_zero_zero _ valid_zero).2 rfl
  have hα : 0 < a.2 := valid_pos ha ha0
  -- the scaled level and contributions
  have ks : ∀ w : num, valid w → kmul a w = of (smul a.1 w.1) (a.2 * w.2) := fun w _ => rfl
  have top_scale : ∀ (m : ℝ) (w : num), valid w →
      topc (a.2 * m) (kmul a w) = f4.rot a.1 (topc m w) := by
    intro m w hw
    unfold topc
    rw [ks w hw, of_snd]
    by_cases hc : 0 < m ∧ w.2 = m
    · have : 0 < a.2 * m := mul_pos hα hc.1
      rw [if_pos ⟨this, by rw [hc.2]⟩, if_pos hc, of_pos (by rw [hc.2]; exact this.ne')]; rfl
    · rw [if_neg hc, if_neg]; · rfl
      rintro ⟨h1, h2⟩
      apply hc
      exact ⟨pos_of_mul_pos_right h1 hα.le, mul_left_cancel₀ hα.ne' h2⟩
  rw [k2_iff hy] at h
  rw [k2_iff (valid_kmul ha hy)]
  have hm : max (kmul a x).2 (kmul a y).2 = a.2 * max x.2 y.2 := by
    simp only [kmul, of_snd]; rw [mul_max_of_nonneg _ _ hα.le]
  rw [hm, top_scale _ _ hx, top_scale _ _ hy, ← f4.rot_add]
  generalize hσ : f4.add (topc (max x.2 y.2) x) (topc (max x.2 y.2) y) = σ at h
  cases σ with
  | o =>
    simp only [f4.rot, res] at h ⊢
    rcases h with h | h
    · left; simp only [kmul, of_snd]; exact mul_lt_mul_of_pos_left h hα
    · right; rw [h]; simp [kmul]
  | e s =>
    have hm0 : 0 < max x.2 y.2 := by
      by_contra hc
      have : topc (max x.2 y.2) x = .o ∧ topc (max x.2 y.2) y = .o := by
        unfold topc; simp [show ¬ (0 < max x.2 y.2) from hc]
      rw [this.1, this.2] at hσ; cases hσ
    simp only [f4.rot, res] at h ⊢
    rw [h]; unfold kmul; simp only
    rw [of_pos (mul_pos hα hm0).ne']

/-! ### K is a pleccative hyperfield -/

/-- K's elements: the real arms (numbers in normal form) -/
abbrev kel := {x : num // valid x}

noncomputable def k_field : plec_hyperfield kel where
  zero := ⟨zero, valid_zero⟩
  one := ⟨of .pos 1, valid_of _ zero_le_one⟩
  add x y := {t | k2 x.1 y.1 t.1}
  mul x y := ⟨kmul x.1 y.1, valid_kmul x.2 y.2⟩
  neg x := x
  turn := ⟨of .plec 1, valid_of _ zero_le_one⟩
  add_comm x y := by ext t; exact k2_comm _ _ _
  add_assoc x y z t := by
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨v, h1, h2⟩
      obtain ⟨w, hw, h3, h4⟩ := (k_assoc x.2 y.2 z.2 t.2).1 ⟨v.1, v.2, h1, h2⟩
      exact ⟨⟨w, hw⟩, h3, h4⟩
    · rintro ⟨v, h1, h2⟩
      obtain ⟨w, hw, h3, h4⟩ := (k_assoc x.2 y.2 z.2 t.2).2 ⟨v.1, v.2, h1, h2⟩
      exact ⟨⟨w, hw⟩, h3, h4⟩
  zero_add x := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    rw [k2_zero_left x.2 t.2, Subtype.ext_iff]
  neg_iff x y := by
    simp only [Set.mem_setOf_eq]
    rw [k_neg_iff x.2 y.2, Subtype.ext_iff]
  reversible x y z h := k_reversible x.2 y.2 z.2 h
  mul_assoc x y z := Subtype.ext (kmul_assoc x.2 y.2 z.2)
  mul_comm x y := Subtype.ext (kmul_comm _ _)
  one_mul x := Subtype.ext (one_kmul x.2)
  zero_mul x := Subtype.ext (zero_kmul _)
  mul_inv x hx := by
    have hx0 : x.1 ≠ zero := fun e => hx (Subtype.ext e)
    have hpos := valid_pos x.2 hx0
    refine ⟨⟨of (sinv x.1.1) (x.1.2)⁻¹, valid_of _ (inv_nonneg.2 x.2.1)⟩, Subtype.ext ?_⟩
    show kmul x.1 (of (sinv x.1.1) (x.1.2)⁻¹) = of .pos 1
    conv_lhs => arg 1; rw [← eq_of_valid x.2]
    rw [kmul_of _ _ x.2.1 (inv_nonneg.2 x.2.1), smul_sinv, mul_inv_cancel₀ hpos.ne']
  zero_ne_one := by
    intro h
    have := congrArg Subtype.val h
    simp only at this
    rw [of_pos one_ne_zero] at this
    exact absurd (congrArg Prod.snd this) (by norm_num)
  distrib a x y t h := k_distrib a.2 x.2 y.2 t.2 h
  turn_cube := by
    apply Subtype.ext
    show kmul (of .plec 1) (kmul (of .plec 1) (of .plec 1)) = of .pos 1
    rw [kmul_of _ _ zero_le_one zero_le_one, kmul_of _ _ zero_le_one (by norm_num)]
    norm_num; rfl
  turn_ne_one := by
    intro h
    have := congrArg Subtype.val h
    simp only at this
    rw [of_eq_of] at this
    norm_num at this
    exact absurd this (by decide)

/-- in K the honest −1 is 1 itself: every element is its own negative -/
example : k_field.neg k_field.one = k_field.one := rfl

/-- so the general theorem says: in K, +1 never cancels |1 -/
example := k_field.turn_never_cancels

end pleccative_real
