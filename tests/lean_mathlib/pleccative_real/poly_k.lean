/-
  Sums of many terms in K, and roots of polynomials over K.

  * `ksum_iff`: the hypersum of any list in K. Take the top size M, add up in F₄
    the signs of the terms that reach M. A sign s gives s·M; 0 gives anything smaller.
  * `root_iff`: so a is a root of c₀ + c₁x + … + cₙxⁿ (0 is in the hypersum of the
    terms cᵢaⁱ) exactly when the signs of the biggest terms cancel in F₄. Sizes of
    roots are where the max is attained twice (the tropical/Newton polygon part),
    and signs of roots are roots of the "initial form" over F₄.
  * `cube_roots_of_one`: x³ + 1 (= x³ − 1 here, since −1 = 1 in K) has exactly the
    three size-1 numbers +1, |1, −1 as roots.

  Multiplicities (Baker–Lorscheid) are studied numerically in python/check_poly_k.py
  and tests/pari/poly_k.gp against Gunn's theorem for tropical extensions.
-/
import pleccative_real.model_k

set_option linter.unusedVariables false

namespace pleccative_real
open pleccative (sign)

set_option maxHeartbeats 1000000 in
/-- **one step**: a state (sign total σ at top size m) plus one more term z -/
theorem kstep {σ : f4} {m : ℝ} (hm : 0 ≤ m) (hσm : σ ≠ .o → 0 < m) {z t : num}
    (hz : valid z) (ht : valid t) :
    (∃ v, valid v ∧ res σ m v ∧ k2 v z t) ↔
      res (f4.add (if max m z.2 = m then σ else .o) (topc (max m z.2) z)) (max m z.2) t := by
  set m3 := max m z.2 with hm3
  cases hσ : σ with
  | e s =>
    have hmpos : 0 < m := hσm (by rw [hσ]; exact fun e => by cases e)
    have hv : valid ((s, m) : num) := ⟨hmpos.le, fun h => absurd h (ne_of_gt hmpos)⟩
    have top_v : topc m3 ((s, m) : num) = if m3 = m then f4.e s else .o := by
      split_ifs with h
      · rw [h]; unfold topc; rw [if_pos ⟨hmpos, rfl⟩]
      · exact topc_lt (lt_of_le_of_ne (le_max_left _ _) (Ne.symm h))
    rw [← top_v]
    constructor
    · rintro ⟨v, -, h1, h2⟩
      simp only [res] at h1; subst h1
      rw [k2_iff hz] at h2
      have : max (s, m).2 z.2 = m3 := rfl
      rw [this] at h2; exact h2
    · intro h
      refine ⟨(s, m), hv, rfl, ?_⟩
      rw [k2_iff hz]; exact h
  | o =>
    simp only [ite_self, f4.o_add]
    by_cases hm0 : m = 0
    · have hm3c : m3 = z.2 := by rw [hm3, hm0]; exact max_eq_right hz.1
      have v0 : ∀ v, valid v → (res .o m v ↔ v = zero) := by
        intro v hv; simp only [res, hm0]
        constructor
        · rintro (h | h); exact absurd h (not_lt.2 hv.1); exact h
        · exact Or.inr
      constructor
      · rintro ⟨v, hv, h1, h2⟩
        have h1' := (v0 v hv).1 h1; subst h1'
        rw [k2_zero_left hz ht] at h2; rw [h2, hm3c]
        by_cases hz0 : z = zero
        · subst hz0; simp [topc_zero, res]
        · rw [topc_eq (valid_pos hz hz0)]; simp only [res]
      · intro h
        refine ⟨zero, valid_zero, (v0 _ valid_zero).2 rfl, ?_⟩
        rw [k2_zero_left hz ht]
        rw [hm3c] at h
        by_cases hz0 : z = zero
        · subst hz0; simp only [topc_zero, res] at h
          rcases h with h | h
          · exact absurd h (not_lt.2 ht.1)
          · rw [h]
        · rw [topc_eq (valid_pos hz hz0)] at h; simp only [res] at h; rw [h]
    · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
      have v_iff' : ∀ v, valid v → (res .o m v ↔ v.2 < m) := by
        intro v hv; simp only [res]
        constructor
        · rintro (h | h); exact h; rw [h]; exact hmpos
        · exact Or.inl
      by_cases hc : m ≤ z.2
      · have hm3c : m3 = z.2 := max_eq_right hc
        have hzpos : 0 < z.2 := lt_of_lt_of_le hmpos hc
        rw [hm3c, topc_eq hzpos]; simp only [res]
        have zz : ((z.1, z.2) : num) = z := rfl
        rw [zz]
        constructor
        · rintro ⟨v, hv, h1, h2⟩
          have h1 := (v_iff' v hv).1 h1
          exact (k2_gt hv hz (lt_of_lt_of_le h1 hc)).1 h2
        · intro h
          exact ⟨zero, valid_zero, (v_iff' _ valid_zero).2 hmpos,
            (k2_gt valid_zero hz hzpos).2 h⟩
      · have hlt : z.2 < m := lt_of_not_ge hc
        have hm3c : m3 = m := max_eq_left hlt.le
        rw [hm3c, topc_lt hlt]; simp only [res]
        constructor
        · rintro ⟨v, hv, h1, h2⟩
          have h1 := (v_iff' v hv).1 h1
          exact Or.inl (lt_of_le_of_lt (k2_size_le hv hz h2) (max_lt h1 hlt))
        · intro h
          have htm : t.2 < m := by
            rcases h with h | h; exact h; rw [h]; exact hmpos
          rcases lt_trichotomy z.2 t.2 with h1 | h1 | h1
          · exact ⟨t, ht, (v_iff' t ht).2 htm, (k2_lt ht hz h1).2 rfl⟩
          · by_cases hzt : z = t
            · rw [← hzt]
              exact ⟨zero, valid_zero, (v_iff' _ valid_zero).2 hmpos,
                (k2_zero_left hz hz).2 rfl⟩
            · have hpos : 0 < z.2 := by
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
          · have hpos : 0 < z.2 := lt_of_le_of_lt ht.1 h1
            refine ⟨z, hz, (v_iff' z hz).2 hlt, ?_⟩
            rw [k2_same hz hpos rfl rfl]; exact Or.inl h1

/-! ### any list -/

/-- t is in the hypersum of a list in K -/
def ksum : List num → num → Prop
  | [], t => t = zero
  | x :: l, t => ∃ v, valid v ∧ ksum l v ∧ k2 v x t

/-- the biggest size in a list -/
noncomputable def ksize : List num → ℝ
  | [] => 0
  | x :: l => max x.2 (ksize l)

/-- the F₄ total of the signs reaching level M -/
noncomputable def fsum (M : ℝ) : List num → f4
  | [] => .o
  | x :: l => f4.add (topc M x) (fsum M l)

theorem ksize_nonneg : ∀ l : List num, 0 ≤ ksize l
  | [] => le_rfl
  | x :: l => le_max_of_le_right (ksize_nonneg l)

theorem le_ksize : ∀ {l : List num} {y : num}, y ∈ l → y.2 ≤ ksize l
  | x :: l, y, h => by
      rcases List.mem_cons.1 h with h | h
      · subst h; exact le_max_left _ _
      · exact (le_ksize h).trans (le_max_right _ _)

theorem fsum_above {M : ℝ} : ∀ {l : List num}, (∀ y ∈ l, y.2 < M) → fsum M l = .o
  | [], _ => rfl
  | x :: l, h => by
      simp only [fsum]
      rw [topc_lt (h x (List.mem_cons_self ..)),
        fsum_above (fun y hy => h y (List.mem_cons_of_mem _ hy))]; rfl

theorem fsum_nonpos {M : ℝ} (hM : ¬ 0 < M) : ∀ l : List num, fsum M l = .o
  | [] => rfl
  | x :: l => by
      simp only [fsum]
      have : topc M x = .o := by unfold topc; rw [if_neg (fun h => hM h.1)]
      rw [this, f4.o_add, fsum_nonpos hM l]

/-- **The hypersum of any list in K.** -/
theorem ksum_iff : ∀ {l : List num}, (∀ y ∈ l, valid y) → ∀ {t : num}, valid t →
    (ksum l t ↔ res (fsum (ksize l) l) (ksize l) t)
  | [], _, t, ht => by
      simp only [ksum, ksize, fsum, res]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exact absurd h (not_lt.2 ht.1)
        · exact h
  | x :: l, hl, t, ht => by
      have hx := hl x (List.mem_cons_self ..)
      have hl' : ∀ y ∈ l, valid y := fun y hy => hl y (List.mem_cons_of_mem _ hy)
      have ih : ∀ v, valid v → (ksum l v ↔ res (fsum (ksize l) l) (ksize l) v) :=
        fun v hv => ksum_iff hl' hv
      have e : (∃ v, valid v ∧ ksum l v ∧ k2 v x t) ↔
          (∃ v, valid v ∧ res (fsum (ksize l) l) (ksize l) v ∧ k2 v x t) := by
        constructor
        · rintro ⟨v, hv, h1, h2⟩; exact ⟨v, hv, (ih v hv).1 h1, h2⟩
        · rintro ⟨v, hv, h1, h2⟩; exact ⟨v, hv, (ih v hv).2 h1, h2⟩
      have hσm : fsum (ksize l) l ≠ .o → 0 < ksize l := by
        intro h; by_contra hc; exact h (fsum_nonpos hc l)
      simp only [ksum]
      rw [e, kstep (ksize_nonneg l) hσm hx ht]
      have hfs : fsum (max (ksize l) x.2) l =
          if max (ksize l) x.2 = ksize l then fsum (ksize l) l else .o := by
        split_ifs with h
        · rw [h]
        · exact fsum_above (fun y hy => lt_of_le_of_lt (le_ksize hy)
            (lt_of_le_of_ne (le_max_left _ _) (Ne.symm h)))
      simp only [ksize, fsum]
      rw [max_comm x.2 (ksize l), hfs, f4.add_comm]

/-! ### roots -/

/-- a is a root of the polynomial with coefficient list cs (constant term first) -/
def is_root (terms : List num) : Prop := ksum terms zero

/-- **Root criterion.** 0 is in the hypersum of the terms exactly when the signs of the
    biggest terms cancel in F₄ (or every term is 0). -/
theorem root_iff {l : List num} (hl : ∀ y ∈ l, valid y) :
    ksum l zero ↔ fsum (ksize l) l = .o := by
  rw [ksum_iff hl valid_zero]
  cases h : fsum (ksize l) l with
  | o => simp [res]
  | e s =>
    simp only [res]
    constructor
    · intro e
      have := congrArg Prod.snd e
      have hpos : 0 < ksize l := by
        by_contra hc; rw [fsum_nonpos hc l] at h; cases h
      simp at this; exact absurd this.symm hpos.ne'
    · intro e; cases e

/-- aⁱ in K -/
noncomputable def kpow (a : num) : ℕ → num
  | 0 => of .pos 1
  | n + 1 => kmul a (kpow a n)

theorem kpow_three {a : num} (ha : valid a) : kpow a 3 = of .pos (a.2 ^ 3) := by
  have one : kmul a (of .pos 1) = a := by rw [kmul_comm, one_kmul ha]
  simp only [kpow, one]
  rw [← eq_of_valid ha, kmul_of _ _ ha.1 ha.1, kmul_of _ _ ha.1 (mul_nonneg ha.1 ha.1)]
  have hs : ∀ s : sign, smul s (smul s s) = .pos := by decide
  by_cases h0 : a.2 = 0
  · simp [h0]
  · rw [hs, of_snd]; congr 1; ring

theorem topc_of {M : ℝ} (hM : 0 < M) (s : sign) : topc M (of s M) = .e s := by
  unfold topc; rw [of_snd, if_pos ⟨hM, rfl⟩, of_pos hM.ne']

theorem topc_of_lt {M r : ℝ} (h : r < M) (s : sign) : topc M (of s r) = .o := by
  apply topc_lt; rw [of_snd]; exact h

/-- **x³ + 1 over K**: its roots are exactly the numbers of size 1, one on each ray.
    (In K, −1 = 1, so this is also x³ − 1: the three rays are the three cube roots of 1.) -/
theorem cube_roots_of_one {a : num} (ha : valid a) :
    ksum [of .pos 1, kpow a 3] zero ↔ a.2 = 1 := by
  have v1 : valid (of .pos 1) := valid_of _ zero_le_one
  have hc : (0 : ℝ) ≤ a.2 ^ 3 := by have := ha.1; positivity
  rw [kpow_three ha]
  have v2 : valid (of .pos (a.2 ^ 3)) := valid_of _ hc
  rw [root_iff (by simp [v1, v2])]
  simp only [fsum, ksize, of_snd]
  rw [max_eq_left hc]
  have cube : a.2 ^ 3 = 1 ↔ a.2 = 1 := pow_eq_one_iff_of_nonneg ha.1 (by norm_num)
  rcases lt_trichotomy (a.2 ^ 3) 1 with c | c | c
  · rw [max_eq_left c.le, topc_of one_pos, topc_of_lt c]
    constructor
    · intro h; cases h
    · intro h; rw [← cube] at h; exact absurd h c.ne
  · rw [c, max_self, topc_of one_pos]
    constructor
    · intro _; exact cube.1 c
    · intro _; rfl
  · rw [max_eq_right c.le, topc_of_lt c, topc_of (lt_trans one_pos c)]
    constructor
    · intro h; cases h
    · intro h; rw [← cube] at h; exact absurd h c.ne'

end pleccative_real
