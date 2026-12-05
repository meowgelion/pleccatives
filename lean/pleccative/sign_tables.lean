/-
  every way to multiply signs

  a sign table m says which sign you get from sign × sign. sizes multiply as usual.

  * distributing over pleccative addition (both sides) is exactly "every row and
    every column of the table is a permutation" (`dist_iff_latin`). those are the
    12 latin squares of order 3.
  * if + also acts as 1, the cyclic table is the only one (`cyclic_unique`).
    and the cyclic table makes | and − mirror twins.
  * of the 81 tables where + acts as 1, 11 are associative, and 8 of those break
    the | / − mirror. none of those 8 distribute. (`counts`)
-/
import pleccative.kim

set_option linter.unusedSimpArgs false

namespace pleccative
open arms

/-- multiply with an arbitrary sign table -/
def tmul (m : sign → sign → sign) (x y : arms) : arms := of (m x.sgn y.sgn) (x.mag * y.mag)

def ldist (m : sign → sign → sign) : Prop := ∀ x y z : arms, tmul m x (y ⊙ z) = tmul m x y ⊙ tmul m x z
def rdist (m : sign → sign → sign) : Prop := ∀ x y z : arms, tmul m (y ⊙ z) x = tmul m y x ⊙ tmul m z x

def rows_inj (m : sign → sign → sign) : Prop := ∀ s t u, t ≠ u → m s t ≠ m s u
def cols_inj (m : sign → sign → sign) : Prop := ∀ s t u, t ≠ u → m t s ≠ m u s

theorem tmul_left (m : sign → sign → sign) (x y : arms) :
    tmul m x y = map (m x.sgn) (scale x.mag y) := by
  rw [← of_sgn_mag y]
  generalize y.sgn = t; generalize y.mag = n
  simp only [tmul, scale_of, map_of, mag_of]
  by_cases h : x.mag * n = 0
  · simp [h]
  · cases n with
    | zero => simp at h
    | succ k => rw [sgn_of (by omega)]

theorem tmul_right (m : sign → sign → sign) (x y : arms) :
    tmul m y x = map (fun t => m t x.sgn) (scale x.mag y) := by
  rw [← of_sgn_mag y]
  generalize y.sgn = t; generalize y.mag = n
  simp only [tmul, scale_of, map_of, mag_of]
  by_cases h : x.mag * n = 0
  · have : n * x.mag = 0 := by rw [Nat.mul_comm]; exact h
    simp [h, this]
  · cases n with
    | zero => simp at h
    | succ k => rw [sgn_of (by omega), Nat.mul_comm]

theorem rows_inj_ldist {m : sign → sign → sign} (h : rows_inj m) : ldist m := by
  intro x y z
  rw [tmul_left, tmul_left, tmul_left, scale_comb, map_comb]
  intro a b hab
  by_cases hne : a = b
  · exact hne
  · exact absurd hab (h _ _ _ hne)

theorem cols_inj_rdist {m : sign → sign → sign} (h : cols_inj m) : rdist m := by
  intro x y z
  rw [tmul_right, tmul_right, tmul_right, scale_comb, map_comb]
  intro a b hab
  by_cases hne : a = b
  · exact hne
  · exact absurd hab (h _ _ _ hne)

/-- if two different signs t, u map to the same thing, x·(t1 + u1) = 0 but x·t1 + x·u1 ≠ 0 -/
theorem ldist_rows_inj {m : sign → sign → sign} (h : ldist m) : rows_inj m := by
  intro s t u htu he
  have := h (of s 1) (of t 1) (of u 1)
  rw [of_cancel htu] at this
  simp only [tmul, mag_of, sgn_of (by decide : 0 < 1), mag_zero, Nat.mul_zero, Nat.mul_one,
    of_zero, he, of_add] at this
  exact absurd this (by simp [zero_eq_of])

theorem rdist_cols_inj {m : sign → sign → sign} (h : rdist m) : cols_inj m := by
  intro s t u htu he
  have := h (of s 1) (of t 1) (of u 1)
  rw [of_cancel htu] at this
  simp only [tmul, mag_of, sgn_of (by decide : 0 < 1), mag_zero, Nat.zero_mul, Nat.mul_one,
    of_zero, he, of_add] at this
  exact absurd this (by simp [zero_eq_of])

/-- **distributive ⟺ latin square** -/
theorem dist_iff_latin (m : sign → sign → sign) :
    (ldist m ∧ rdist m) ↔ (rows_inj m ∧ cols_inj m) :=
  ⟨fun ⟨l, r⟩ => ⟨ldist_rows_inj l, rdist_cols_inj r⟩,
   fun ⟨l, r⟩ => ⟨rows_inj_ldist l, cols_inj_rdist r⟩⟩

/-- **with + as 1, distributivity forces the cyclic table** -/
theorem cyclic_unique (m : sign → sign → sign)
    (hl : ∀ s, m .pos s = s) (hr : ∀ s, m s .pos = s) (hd : ldist m ∧ rdist m) :
    ∀ a b, m a b = a * b := by
  obtain ⟨ri, ci⟩ := (dist_iff_latin m).1 hd
  have r1 := ri .neg .pos .neg (by decide); have r2 := ri .neg .pos .plec (by decide)
  have r3 := ri .neg .neg .plec (by decide); have r4 := ri .plec .pos .neg (by decide)
  have r5 := ri .plec .pos .plec (by decide); have r6 := ri .plec .neg .plec (by decide)
  have c1 := ci .neg .pos .neg (by decide); have c2 := ci .neg .pos .plec (by decide)
  have c3 := ci .neg .neg .plec (by decide); have c4 := ci .plec .pos .neg (by decide)
  have c5 := ci .plec .pos .plec (by decide); have c6 := ci .plec .neg .plec (by decide)
  simp only [hl, hr] at r1 r2 r3 r4 r5 r6 c1 c2 c3 c4 c5 c6
  intro a b
  generalize hnn : m .neg .neg = e1 at *
  generalize hnp : m .neg .plec = e2 at *
  generalize hpn : m .plec .neg = e3 at *
  generalize hpp : m .plec .plec = e4 at *
  cases a <;> cases b <;> (try simp only [hl, hr]) <;> (try rfl) <;>
    (try rw [hnn]) <;> (try rw [hnp]) <;> (try rw [hpn]) <;> (try rw [hpp]) <;>
    revert r1 r2 r3 r4 r5 r6 c1 c2 c3 c4 c5 c6 <;>
    cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> intros <;>
    first | rfl | simp_all | contradiction

/-! ### the finite census -/

def signs : List sign := [.pos, .neg, .plec]

/-- the table with + as 1 and the four remaining entries given -/
def idtable (nn np pn pp : sign) : sign → sign → sign
  | .pos, s => s
  | s, .pos => s
  | .neg, .neg => nn
  | .neg, .plec => np
  | .plec, .neg => pn
  | .plec, .plec => pp

def assoc_b (m : sign → sign → sign) : Bool :=
  signs.all fun a => signs.all fun b => signs.all fun c => m (m a b) c == m a (m b c)

def latin_b (m : sign → sign → sign) : Bool :=
  signs.all fun s => signs.all fun t => signs.all fun u =>
    t == u || (m s t != m s u && m t s != m u s)

def swap_nq : sign → sign
  | .pos => .pos
  | .neg => .plec
  | .plec => .neg

def twins_b (m : sign → sign → sign) : Bool :=
  signs.all fun a => signs.all fun b => swap_nq (m a b) == m (swap_nq a) (swap_nq b)

def idtables : List (sign → sign → sign) :=
  signs.flatMap fun a => signs.flatMap fun b => signs.flatMap fun c => signs.map fun d =>
    idtable a b c d

theorem counts :
    idtables.length = 81 ∧
    (idtables.filter assoc_b).length = 11 ∧
    (idtables.filter (fun m => assoc_b m && !twins_b m)).length = 8 ∧
    (idtables.filter latin_b).length = 1 := by
  decide

/-! ### the named tables from the compendium -/

def cyclic_t : sign → sign → sign := fun a b => a * b
def absorbing_t : sign → sign → sign := sign.absorb
def steiner_t : sign → sign → sign := fun a b => if a = b then a else
  match a, b with
  | .pos, .neg => .plec | .neg, .pos => .plec
  | .pos, .plec => .neg | .plec, .pos => .neg
  | _, _ => .pos
/-- 2 − x − y mod 3 with + = 0, − = 1, | = 2 -/
def quasi_t : sign → sign → sign
  | .pos, .pos => .plec | .pos, .neg => .neg | .pos, .plec => .pos
  | .neg, .pos => .neg | .neg, .neg => .pos | .neg, .plec => .plec
  | .plec, .pos => .pos | .plec, .neg => .plec | .plec, .plec => .neg

theorem named_tables :
    (assoc_b cyclic_t, latin_b cyclic_t, twins_b cyclic_t) = (true, true, true) ∧
    (assoc_b absorbing_t, latin_b absorbing_t, twins_b absorbing_t) = (true, false, false) ∧
    (assoc_b steiner_t, latin_b steiner_t, twins_b steiner_t) = (false, true, true) ∧
    (assoc_b quasi_t, latin_b quasi_t, twins_b quasi_t) = (false, true, false) := by
  decide

end pleccative
