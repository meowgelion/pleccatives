/-
  Tropical pleccatives with real sizes.

  The rule (`pleccative.tmem` in the core package, sizes ≤ 3 there):
    unequal sizes: the bigger one wins
    equal sizes, same ray: that number
    equal sizes, different rays: either of them, or anything strictly smaller on any ray

  What's proved here, for all real sizes:
  * `tsum_iff`: the hypersum of any list is described by two things, the top size m
    and the set T of rays that reach it. One ray in T gives just that number. Two or
    more give those top numbers plus everything smaller than m.
  * `t_assoc`: so the brackets never matter.
  * `two_cancellers`: +1 cancels against −1 and against |1. This is the stipulation the
    arms wanted, and it holds here with associativity.
  * `not_a_hyperfield`: the price is unique negatives. By `turn_never_cancels`, no
    pleccative hyperfield can have this addition.
-/
import pleccative_real.model_k

set_option linter.unusedVariables false

namespace pleccative_real
open pleccative (sign)

/-- t ∈ x ⊞ y, tropical pleccatives -/
def tadd (x y t : num) : Prop :=
  if y.2 < x.2 then t = x
  else if x.2 < y.2 then t = y
  else if x.2 = 0 ∨ x.1 = y.1 then t = x
  else t = x ∨ t = y ∨ t.2 < x.2

theorem tadd_tie_diff {x y t : num} (hx : 0 < x.2) (e : x.2 = y.2) (hs : x.1 ≠ y.1) :
    tadd x y t ↔ t = x ∨ t = y ∨ t.2 < x.2 := by
  unfold tadd; rw [if_neg (by rw [e]; exact lt_irrefl _), if_neg (by rw [e]; exact lt_irrefl _),
    if_neg (by rintro (h | h); exact hx.ne' h; exact hs h)]

theorem tadd_comm {x y t : num} (hx : valid x) (hy : valid y) : tadd x y t ↔ tadd y x t := by
  unfold tadd
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · simp [h, not_lt.2 h.le]
  · have e : x = y ∨ (0 < x.2 ∧ x.1 ≠ y.1) := by
      by_cases h0 : x.2 = 0
      · left; rw [eq_zero_of_size hx h0, eq_zero_of_size hy (h ▸ h0)]
      · by_cases hs : x.1 = y.1
        · left; exact valid_ext hx hy h (fun _ => hs)
        · right; exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), hs⟩
    rcases e with e | ⟨hp, hs⟩
    · subst e; rfl
    · have hs' : y.1 ≠ x.1 := fun e => hs e.symm
      change tadd x y t ↔ tadd y x t
      rw [tadd_tie_diff hp h hs, tadd_tie_diff (h ▸ hp) h.symm hs', ← h]; tauto
  · simp [h, not_lt.2 h.le]

theorem tadd_size_le {x y t : num} (hx : valid x) (hy : valid y) (h : tadd x y t) :
    t.2 ≤ max x.2 y.2 := by
  unfold tadd at h
  split_ifs at h with h1 h2 h3
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _
  · rw [h]; exact le_max_left _ _
  · rcases h with h | h | h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _
    · exact h.le.trans (le_max_left _ _)

theorem zero_tadd {x t : num} (hx : valid x) : tadd zero x t ↔ t = x := by
  unfold tadd
  by_cases h0 : x.2 = 0
  · rw [eq_zero_of_size hx h0]; simp
  · have : (0 : ℝ) < x.2 := lt_of_le_of_ne hx.1 (Ne.symm h0)
    simp [this, not_lt.2 this.le]

/-! ### the state: top size and the rays that reach it -/

/-- what a state (rays T at top size m) allows -/
def tres (T : Finset sign) (m : ℝ) (t : num) : Prop :=
  (0 < m ∧ t.2 = m ∧ t.1 ∈ T) ∨ (2 ≤ T.card ∧ t.2 < m) ∨ (m = 0 ∧ t = zero)

/-- the biggest size in a list -/
noncomputable def msize : List num → ℝ
  | [] => 0
  | x :: l => max x.2 (msize l)

/-- the rays that reach level M -/
noncomputable def tops (M : ℝ) : List num → Finset sign
  | [] => ∅
  | x :: l => (if 0 < M ∧ x.2 = M then {x.1} else ∅) ∪ tops M l

theorem mem_tops {M : ℝ} {s : sign} : ∀ {l : List num},
    s ∈ tops M l ↔ ∃ y ∈ l, 0 < M ∧ y.2 = M ∧ y.1 = s
  | [] => by simp [tops]
  | x :: l => by
      simp only [tops, Finset.mem_union, mem_tops, List.mem_cons]
      constructor
      · rintro (h | ⟨y, hy, h⟩)
        · split_ifs at h with hc
          · exact ⟨x, Or.inl rfl, hc.1, hc.2, (Finset.mem_singleton.1 h).symm⟩
          · simp at h
        · exact ⟨y, Or.inr hy, h⟩
      · rintro ⟨y, hy | hy, h⟩
        · subst hy; left; rw [if_pos ⟨h.1, h.2.1⟩, h.2.2]; exact Finset.mem_singleton_self _
        · right; exact ⟨y, hy, h⟩

theorem msize_nonneg : ∀ l : List num, 0 ≤ msize l
  | [] => le_rfl
  | x :: l => le_max_of_le_right (msize_nonneg l)

theorem le_msize : ∀ {l : List num} {y : num}, y ∈ l → y.2 ≤ msize l
  | x :: l, y, h => by
      rcases List.mem_cons.1 h with h | h
      · subst h; exact le_max_left _ _
      · exact (le_msize h).trans (le_max_right _ _)

theorem msize_attained : ∀ {l : List num}, 0 < msize l → ∃ y ∈ l, y.2 = msize l
  | [], h => absurd h (lt_irrefl 0)
  | x :: l, h => by
      simp only [msize] at h ⊢
      rcases le_total (msize l) x.2 with c | c
      · exact ⟨x, List.mem_cons_self .., (max_eq_left c).symm⟩
      · rw [max_eq_right c] at h ⊢
        obtain ⟨y, hy, e⟩ := msize_attained h
        exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-! ### one step: adding a number to a state -/

/-- a size-m number on some other ray than s -/
def other (s : sign) : sign := if s = .pos then .neg else .pos

theorem other_ne (s : sign) : other s ≠ s := by cases s <;> decide

theorem tadd_tie_self {x : num} (hx : valid x) {y : num} (hy : valid y) (e : x.2 = y.2) :
    tadd x y x := by
  unfold tadd; rw [if_neg (by rw [e]; exact lt_irrefl _), if_neg (by rw [e]; exact lt_irrefl _)]
  split_ifs <;> simp

theorem tadd_gt {x y t : num} (h : x.2 < y.2) : tadd x y t ↔ t = y := by
  unfold tadd; rw [if_neg (not_lt.2 h.le), if_pos h]

theorem tadd_lt {x y t : num} (h : y.2 < x.2) : tadd x y t ↔ t = x := by
  unfold tadd; rw [if_pos h]

theorem tres_size_le {T : Finset sign} {m : ℝ} (hm : 0 ≤ m) {v : num} (h : tres T m v) : v.2 ≤ m := by
  rcases h with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨h1, h2⟩
  · exact h.le
  · exact h.le
  · rw [h2, h1]

/-- where the state goes after adding z -/
noncomputable def next (T : Finset sign) (m : ℝ) (z : num) : Finset sign :=
  if z.2 < m then T else if m < z.2 then {z.1} else if 0 < m then insert z.1 T else ∅

set_option maxHeartbeats 1000000 in
theorem step {T : Finset sign} {m : ℝ} (hm : 0 ≤ m) (h0 : m = 0 → T = ∅)
    (h1 : 0 < m → T.Nonempty) {z t : num} (hz : valid z) (ht : valid t) :
    (∃ v, valid v ∧ tres T m v ∧ tadd v z t) ↔ tres (next T m z) (max m z.2) t := by
  unfold next
  rcases lt_trichotomy z.2 m with c | c | c
  · -- z is below the top: the state doesn't change
    have mpos : 0 < m := lt_of_le_of_lt hz.1 c
    rw [if_pos c, max_eq_left c.le]
    constructor
    · rintro ⟨v, hv, hvT, hvt⟩
      rcases hvT with ⟨-, e, hs⟩ | ⟨hc, hlt⟩ | ⟨hm0, -⟩
      · rw [tadd_lt (e ▸ c)] at hvt; subst hvt; exact Or.inl ⟨mpos, e, hs⟩
      · exact Or.inr (Or.inl ⟨hc, lt_of_le_of_lt (tadd_size_le hv hz hvt) (max_lt hlt c)⟩)
      · exact absurd hm0 mpos.ne'
    · rintro (⟨-, e, hs⟩ | ⟨hc, hlt⟩ | ⟨hm0, -⟩)
      · exact ⟨t, ht, Or.inl ⟨mpos, e, hs⟩, (tadd_lt (e ▸ c)).2 rfl⟩
      · rcases lt_trichotomy z.2 t.2 with d | d | d
        · exact ⟨t, ht, Or.inr (Or.inl ⟨hc, hlt⟩), (tadd_lt d).2 rfl⟩
        · exact ⟨t, ht, Or.inr (Or.inl ⟨hc, hlt⟩), tadd_tie_self ht hz d.symm⟩
        · -- t is smaller than z: tie z with a same-size number on another ray
          have zpos : 0 < z.2 := lt_of_le_of_lt ht.1 d
          have hv : valid ((other z.1, z.2) : num) := ⟨zpos.le, fun e => absurd e zpos.ne'⟩
          refine ⟨(other z.1, z.2), hv, Or.inr (Or.inl ⟨hc, c⟩), ?_⟩
          rw [tadd_tie_diff (x := (other z.1, z.2)) (y := z) zpos rfl (other_ne z.1)]
          exact Or.inr (Or.inr d)
      · exact absurd hm0 mpos.ne'
  · -- z ties the top
    rw [if_neg (not_lt.2 c.ge), if_neg (not_lt.2 c.le), max_eq_left c.le]
    by_cases mpos : 0 < m
    · rw [if_pos mpos]
      have zpos : 0 < z.2 := c ▸ mpos
      constructor
      · rintro ⟨v, hv, hvT, hvt⟩
        rcases hvT with ⟨-, e, hs⟩ | ⟨hc, hlt⟩ | ⟨hm0, -⟩
        · by_cases hsz : v.1 = z.1
          · have : v = z := valid_ext hv hz (e.trans c.symm) (fun _ => hsz)
            subst this
            unfold tadd at hvt
            simp only [lt_irrefl, if_false, hsz, or_true, if_true] at hvt
            subst hvt; exact Or.inl ⟨mpos, e, Finset.mem_insert_of_mem hs⟩
          · rw [tadd_tie_diff (e ▸ mpos) (e.trans c.symm) hsz] at hvt
            rcases hvt with h | h | h
            · subst h; exact Or.inl ⟨mpos, e, Finset.mem_insert_of_mem hs⟩
            · subst h; exact Or.inl ⟨mpos, c, Finset.mem_insert_self _ _⟩
            · refine Or.inr (Or.inl ⟨?_, e ▸ h⟩)
              have : ({z.1, v.1} : Finset sign) ⊆ insert z.1 T := by
                intro s hs'; simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
                rcases hs' with h' | h'
                · rw [h']; exact Finset.mem_insert_self _ _
                · rw [h']; exact Finset.mem_insert_of_mem hs
              calc 2 = ({z.1, v.1} : Finset sign).card := by
                    rw [Finset.card_pair (fun e => hsz e.symm)]
                _ ≤ _ := Finset.card_le_card this
        · rw [tadd_gt (c ▸ hlt)] at hvt; subst hvt
          exact Or.inl ⟨mpos, c, Finset.mem_insert_self _ _⟩
        · exact absurd hm0 mpos.ne'
      · obtain ⟨s0, hs0⟩ := h1 mpos
        rintro (⟨-, e, hs⟩ | ⟨hc, hlt⟩ | ⟨hm0, -⟩)
        · rcases Finset.mem_insert.1 hs with hs | hs
          · -- t = z: use any top v
            have tz : t = z := valid_ext ht hz (e.trans c.symm) (fun _ => hs)
            subst tz
            have hv : valid ((s0, m) : num) := ⟨hm, fun e => absurd e mpos.ne'⟩
            refine ⟨(s0, m), hv, Or.inl ⟨mpos, rfl, hs0⟩, ?_⟩
            by_cases hsz : s0 = t.1
            · have : ((s0, m) : num) = t := Prod.ext hsz e.symm
              rw [this]; exact tadd_tie_self ht ht rfl
            · rw [tadd_tie_diff mpos e.symm hsz]; exact Or.inr (Or.inl rfl)
          · exact ⟨t, ht, Or.inl ⟨mpos, e, hs⟩, tadd_tie_self ht hz (e.trans c.symm)⟩
        · -- two rays at the top, one of them in T and not z's
          obtain ⟨s, hsT, hsz⟩ : ∃ s ∈ T, s ≠ z.1 := by
            by_contra hno
            push_neg at hno
            have : insert z.1 T ⊆ {z.1} := by
              intro s hs; rcases Finset.mem_insert.1 hs with h | h
              · rw [h]; exact Finset.mem_singleton_self _
              · rw [hno s h]; exact Finset.mem_singleton_self _
            have := Finset.card_le_card this
            simp at this; omega
          have hv : valid ((s, m) : num) := ⟨hm, fun e => absurd e mpos.ne'⟩
          refine ⟨(s, m), hv, Or.inl ⟨mpos, rfl, hsT⟩, ?_⟩
          rw [tadd_tie_diff mpos c.symm hsz]; exact Or.inr (Or.inr hlt)
        · exact absurd hm0 mpos.ne'
    · -- everything is zero
      rw [if_neg mpos]
      have m0 : m = 0 := le_antisymm (not_lt.1 mpos) hm
      have z0 : z = zero := eq_zero_of_size hz (c.trans m0)
      subst z0
      constructor
      · rintro ⟨v, hv, hvT, hvt⟩
        have v0 : v = zero := eq_zero_of_size hv (le_antisymm (m0 ▸ tres_size_le hm hvT) hv.1)
        subst v0
        rw [zero_tadd valid_zero] at hvt
        exact Or.inr (Or.inr ⟨m0, hvt⟩)
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h mpos
        · simp at h
        · exact ⟨zero, valid_zero, Or.inr (Or.inr ⟨m0, rfl⟩), (zero_tadd valid_zero).2 h⟩
  · -- z is above everything: only z survives
    have zpos : 0 < z.2 := lt_of_le_of_lt hm c
    rw [if_neg (not_lt.2 c.le), if_pos c, max_eq_right c.le]
    have tz : tres {z.1} z.2 t ↔ t = z := by
      constructor
      · rintro (⟨-, e, hs⟩ | ⟨hc, -⟩ | ⟨h, -⟩)
        · exact valid_ext ht hz e (fun _ => Finset.mem_singleton.1 hs)
        · simp at hc
        · exact absurd h zpos.ne'
      · rintro rfl; exact Or.inl ⟨zpos, rfl, Finset.mem_singleton_self _⟩
    rw [tz]
    constructor
    · rintro ⟨v, hv, hvT, hvt⟩
      exact (tadd_gt (lt_of_le_of_lt (tres_size_le hm hvT) c)).1 hvt
    · intro htz; rw [htz]
      by_cases mpos : 0 < m
      · obtain ⟨s, hs⟩ := h1 mpos
        exact ⟨(s, m), ⟨hm, fun e => absurd e mpos.ne'⟩, Or.inl ⟨mpos, rfl, hs⟩,
          (tadd_gt c).2 rfl⟩
      · have m0 : m = 0 := le_antisymm (not_lt.1 mpos) hm
        exact ⟨zero, valid_zero, Or.inr (Or.inr ⟨m0, rfl⟩), (tadd_gt (show (zero : num).2 < z.2 from zpos)).2 rfl⟩

/-! ### any list -/

/-- t is in the hypersum of a list (folded from the right) -/
def tsum : List num → num → Prop
  | [], t => t = zero
  | x :: l, t => ∃ v, valid v ∧ tsum l v ∧ tadd v x t

theorem tops_above {M : ℝ} : ∀ {l : List num}, (∀ y ∈ l, y.2 < M) → tops M l = ∅
  | [], _ => rfl
  | x :: l, h => by
      simp only [tops]
      rw [if_neg (fun hc => (h x (List.mem_cons_self ..)).ne hc.2),
        tops_above (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      rfl

theorem tops_cons_next {x : num} {l : List num} (hx : valid x) :
    next (tops (msize l) l) (msize l) x = tops (msize (x :: l)) (x :: l) := by
  have hl := @le_msize l
  simp only [msize, next]
  rcases lt_trichotomy x.2 (msize l) with c | c | c
  · rw [if_pos c, max_eq_right c.le]; simp only [tops]
    rw [if_neg (fun h => c.ne h.2)]; simp
  · rw [if_neg (not_lt.2 c.ge), if_neg (not_lt.2 c.le), max_eq_left c.ge]
    simp only [tops]
    by_cases mpos : 0 < msize l
    · rw [if_pos mpos, if_pos ⟨by rw [c]; exact mpos, by trivial⟩]; rw [c]; ext s; simp
    · rw [if_neg mpos, if_neg (fun h => mpos (c ▸ h.1))]
      have m0 : msize l = 0 := le_antisymm (not_lt.1 mpos) (msize_nonneg l)
      have : tops (msize l) l = ∅ := by
        ext s; simp only [mem_tops, Finset.notMem_empty, iff_false]
        rintro ⟨y, -, h, -⟩; exact mpos h
      rw [c, this]; rfl
  · rw [if_neg (not_lt.2 c.le), if_pos c, max_eq_left c.le]
    simp only [tops]
    rw [if_pos ⟨lt_of_le_of_lt (msize_nonneg l) c, by trivial⟩,
      tops_above (fun y hy => lt_of_le_of_lt (hl hy) c)]
    rfl

/-- **The hypersum of any list of tropical pleccatives**: look at the top size and
    the rays that reach it. -/
theorem tsum_iff : ∀ {l : List num}, (∀ y ∈ l, valid y) → ∀ {t : num}, valid t →
    (tsum l t ↔ tres (tops (msize l) l) (msize l) t)
  | [], _, t, ht => by
      simp only [tsum, msize, tops, tres]
      constructor
      · intro h; simp [h]
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h (lt_irrefl 0)
        · simp at h
        · exact h
  | x :: l, hl, t, ht => by
      have hx := hl x (List.mem_cons_self ..)
      have hl' : ∀ y ∈ l, valid y := fun y hy => hl y (List.mem_cons_of_mem _ hy)
      simp only [tsum]
      have ih : ∀ v, valid v → (tsum l v ↔ tres (tops (msize l) l) (msize l) v) :=
        fun v hv => tsum_iff hl' hv
      have e : (∃ v, valid v ∧ tsum l v ∧ tadd v x t) ↔
          (∃ v, valid v ∧ tres (tops (msize l) l) (msize l) v ∧ tadd v x t) := by
        constructor
        · rintro ⟨v, hv, h1, h2⟩; exact ⟨v, hv, (ih v hv).1 h1, h2⟩
        · rintro ⟨v, hv, h1, h2⟩; exact ⟨v, hv, (ih v hv).2 h1, h2⟩
      rw [e, step (msize_nonneg l) ?_ ?_ hx ht, tops_cons_next hx]
      · simp only [msize]; rw [max_comm]
      · intro m0; ext s; simp only [mem_tops, Finset.notMem_empty, iff_false]
        rintro ⟨y, -, h, -⟩; exact absurd m0 h.ne'
      · intro mpos
        obtain ⟨y, hy, e⟩ := msize_attained mpos
        exact ⟨y.1, mem_tops.2 ⟨y, hy, mpos, e, rfl⟩⟩

theorem tops_perm {M : ℝ} {l l' : List num} (h : ∀ y, y ∈ l ↔ y ∈ l') : tops M l = tops M l' := by
  ext s; simp only [mem_tops, h]

theorem msize_perm {l l' : List num} (h : l.Perm l') : msize l = msize l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [msize, ih]
  | swap x y l => simp only [msize]; exact max_left_comm _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Tropical pleccatives are associative, for all real sizes.** -/
theorem t_assoc {x y z t : num} (hx : valid x) (hy : valid y) (hz : valid z) (ht : valid t) :
    (∃ v, valid v ∧ tadd x y v ∧ tadd v z t) ↔ (∃ v, valid v ∧ tadd y z v ∧ tadd x v t) := by
  -- (x ⊞ y) ⊞ z is the list [z, y, x]; x ⊞ (y ⊞ z) = (y ⊞ z) ⊞ x is [x, z, y]
  have single : ∀ {a u : num}, valid a → valid u → (tsum [a] u ↔ u = a) := by
    intro a u ha hu
    simp only [tsum]
    constructor
    · rintro ⟨v, hv, rfl, h⟩; exact (zero_tadd ha).1 h
    · rintro rfl; exact ⟨zero, valid_zero, rfl, (zero_tadd ha).2 rfl⟩
  have pair : ∀ {a b u : num}, valid a → valid b → valid u → (tsum [b, a] u ↔ tadd a b u) := by
    intro a b u ha hb hu
    simp only [tsum]
    constructor
    · rintro ⟨v, hv, ⟨w, hw, rfl, h1⟩, h2⟩
      rw [(zero_tadd ha).1 h1] at h2; exact h2
    · intro h; exact ⟨a, ha, ⟨zero, valid_zero, rfl, (zero_tadd ha).2 rfl⟩, h⟩
  have L : (∃ v, valid v ∧ tadd x y v ∧ tadd v z t) ↔ tsum [z, y, x] t := by
    show _ ↔ ∃ v, valid v ∧ tsum [y, x] v ∧ tadd v z t
    constructor
    · rintro ⟨v, hv, h1, h2⟩; exact ⟨v, hv, (pair hx hy hv).2 h1, h2⟩
    · rintro ⟨v, hv, h1, h2⟩; exact ⟨v, hv, (pair hx hy hv).1 h1, h2⟩
  have R : (∃ v, valid v ∧ tadd y z v ∧ tadd x v t) ↔ tsum [x, z, y] t := by
    show _ ↔ ∃ v, valid v ∧ tsum [z, y] v ∧ tadd v x t
    constructor
    · rintro ⟨v, hv, h1, h2⟩; exact ⟨v, hv, (pair hy hz hv).2 h1, (tadd_comm hx hv).1 h2⟩
    · rintro ⟨v, hv, h1, h2⟩; exact ⟨v, hv, (pair hy hz hv).1 h1, (tadd_comm hv hx).1 h2⟩
  have v1 : ∀ w ∈ [z, y, x], valid w := by simp [hx, hy, hz]
  have v2 : ∀ w ∈ [x, z, y], valid w := by simp [hx, hy, hz]
  rw [L, R, tsum_iff v1 ht, tsum_iff v2 ht,
    msize_perm (show [z, y, x].Perm [x, z, y] from
      (List.Perm.cons z (List.Perm.swap x y [])).trans (List.Perm.swap x z [y])),
    tops_perm (l' := [x, z, y]) (by intro w; simp; tauto)]

/-! ### both cancellers, and what that costs -/

/-- **+1 cancels against both −1 and |1**, with an associative addition -/
theorem two_cancellers : tadd (of .pos 1) (of .neg 1) zero ∧ tadd (of .pos 1) (of .plec 1) zero := by
  rw [of_pos one_ne_zero, of_pos one_ne_zero, of_pos one_ne_zero]
  refine ⟨(tadd_tie_diff (x := ((sign.pos, 1) : num)) (y := (sign.neg, 1)) one_pos rfl
      (by decide)).2 (Or.inr (Or.inr one_pos)),
    (tadd_tie_diff (x := ((sign.pos, 1) : num)) (y := (sign.plec, 1)) one_pos rfl
      (by decide)).2 (Or.inr (Or.inr one_pos))⟩

/-- in general: 0 ∈ x ⊞ y iff both are 0, or same size on different rays -/
theorem zero_mem_tadd {x y : num} (hx : valid x) (hy : valid y) :
    tadd x y zero ↔ (x = zero ∧ y = zero) ∨ (0 < x.2 ∧ x.2 = y.2 ∧ x.1 ≠ y.1) := by
  rcases lt_trichotomy x.2 y.2 with c | c | c
  · rw [tadd_gt c]
    have : y ≠ zero := fun e => by rw [e] at c; exact absurd c (not_lt.2 hx.1)
    constructor
    · intro e; exact absurd e.symm this
    · rintro (⟨-, e⟩ | ⟨-, e, -⟩); exact absurd e this; exact absurd e c.ne
  · by_cases x0 : x.2 = 0
    · have ex := eq_zero_of_size hx x0
      have ey := eq_zero_of_size hy (c ▸ x0)
      subst ex; rw [ey, zero_tadd valid_zero]; simp
    · have xpos : 0 < x.2 := lt_of_le_of_ne hx.1 (Ne.symm x0)
      by_cases hs : x.1 = y.1
      · have : x = y := valid_ext hx hy c (fun _ => hs)
        subst this
        unfold tadd; simp only [lt_irrefl, if_false, hs, or_true, if_true]
        constructor
        · intro e; exact absurd (congrArg Prod.snd e) (by simp; exact fun e => x0 e.symm)
        · rintro (⟨e, -⟩ | ⟨-, -, h⟩); exact e.symm; exact absurd rfl h
      · rw [tadd_tie_diff xpos c hs]
        constructor
        · intro; exact Or.inr ⟨xpos, c, hs⟩
        · intro; exact Or.inr (Or.inr xpos)
  · rw [tadd_lt c]
    have : x ≠ zero := fun e => by rw [e] at c; exact absurd c (not_lt.2 hy.1)
    constructor
    · intro e; exact absurd e.symm this
    · rintro (⟨e, -⟩ | ⟨-, e, -⟩); exact absurd e this; exact absurd e c.ne'

/-- **No pleccative hyperfield has this addition.** Its turn would have to cancel 1
    (`turn_never_cancels`), and here it does. Unique negatives is what's lost. -/
theorem not_a_hyperfield (H : plec_hyperfield kel)
    (hadd : ∀ x y : kel, H.add x y = {t | tadd x.1 y.1 t.1})
    (hz : H.zero = ⟨zero, valid_zero⟩) (h1 : H.one = ⟨of .pos 1, valid_of _ zero_le_one⟩)
    (hw : H.turn = ⟨of .plec 1, valid_of _ zero_le_one⟩) : False := by
  apply (H.turn_never_cancels).1
  rw [hadd, hz, h1, hw]
  exact two_cancellers.2

end pleccative_real
