/-
  Hyperaddition with real sizes.

  Same idea as `pleccative.hyper`: throw everything on a pile, keep a total per
  ray, and ask what the pile can annihilate down to. Over the reals the parity
  conditions disappear:

  * `hyper_pos_iff` etc: x is in the hypersum iff, after taking x off its own
    ray, the three totals are the sides of a (possibly flat) triangle.
  * `hyper_ball`: the hypersum is exactly the closed ball of radius
    (smallest total) around Balance, in the tree distance of the tripod.
  * `balance_in_hyper`: Balance is always reachable. (Over the integers it
    isn't when the smallest total is odd: `pleccative.balance_iff`.)
  * `sound` / `complete`: every bracketing lands in the hypersum, and every
    point of the hypersum is the value of some bracketing.
  * `balance_unique`: Balance is the only fair single-valued answer.
-/
import pleccative_real.arms

set_option linter.unusedVariables false

namespace pleccative_real
open pleccative (sign)

structure pile where
  pos  : ℝ
  neg  : ℝ
  plec : ℝ

namespace pile

instance : Add pile := ⟨fun a b => ⟨a.pos + b.pos, a.neg + b.neg, a.plec + b.plec⟩⟩

@[simp] theorem add_pos' (a b : pile) : (a + b).pos = a.pos + b.pos := rfl
@[simp] theorem add_neg' (a b : pile) : (a + b).neg = a.neg + b.neg := rfl
@[simp] theorem add_plec' (a b : pile) : (a + b).plec = a.plec + b.plec := rfl

theorem ext' {a b : pile} (h1 : a.pos = b.pos) (h2 : a.neg = b.neg) (h3 : a.plec = b.plec) :
    a = b := by
  cases a; cases b; simp_all

/-- all three totals are ≥ 0 -/
def ok (p : pile) : Prop := 0 ≤ p.pos ∧ 0 ≤ p.neg ∧ 0 ≤ p.plec

end pile

/-- what a single number puts on the pile -/
def ray_pile : sign → ℝ → pile
  | .pos, r  => ⟨r, 0, 0⟩
  | .neg, r  => ⟨0, r, 0⟩
  | .plec, r => ⟨0, 0, r⟩

def raw (x : num) : pile := ray_pile x.1 x.2

@[simp] theorem raw_of (s : sign) (r : ℝ) : raw (of s r) = ray_pile s r := by
  unfold raw of
  by_cases h : r = 0
  · subst h; simp only [if_pos rfl]; cases s <;> rfl
  · simp [h]

/-- `in_hyper p x`: the pile p can be annihilated down to x. u is the amount
    cancelled between + and −, v between + and |, w between − and |. -/
def in_hyper (p : pile) (x : num) : Prop :=
  ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
    p.pos  = (raw x).pos  + u + v ∧
    p.neg  = (raw x).neg  + u + w ∧
    p.plec = (raw x).plec + v + w

/-- three lengths make a (possibly flat) triangle -/
def tri (a b c : ℝ) : Prop := a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

/-! ### the triangle picture, with no parity condition -/

theorem hyper_pos_iff (p : pile) {r : ℝ} (hr : 0 ≤ r) :
    in_hyper p (of .pos r) ↔ r ≤ p.pos ∧ tri (p.pos - r) p.neg p.plec := by
  simp only [in_hyper, raw_of, ray_pile, tri]
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, t1, t2, t3⟩
    exact ⟨(p.pos - r + p.neg - p.plec) / 2, (p.pos - r + p.plec - p.neg) / 2,
      (p.neg + p.plec - (p.pos - r)) / 2, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩

theorem hyper_neg_iff (p : pile) {r : ℝ} (hr : 0 ≤ r) :
    in_hyper p (of .neg r) ↔ r ≤ p.neg ∧ tri p.pos (p.neg - r) p.plec := by
  simp only [in_hyper, raw_of, ray_pile, tri]
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, t1, t2, t3⟩
    exact ⟨(p.pos + (p.neg - r) - p.plec) / 2, (p.pos + p.plec - (p.neg - r)) / 2,
      ((p.neg - r) + p.plec - p.pos) / 2, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩

theorem hyper_plec_iff (p : pile) {r : ℝ} (hr : 0 ≤ r) :
    in_hyper p (of .plec r) ↔ r ≤ p.plec ∧ tri p.pos p.neg (p.plec - r) := by
  simp only [in_hyper, raw_of, ray_pile, tri]
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, t1, t2, t3⟩
    exact ⟨(p.pos + p.neg - (p.plec - r)) / 2, (p.pos + (p.plec - r) - p.neg) / 2,
      (p.neg + (p.plec - r) - p.pos) / 2, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩

/-- **A pile can vanish completely iff its totals form a triangle.**
    (Over the integers you also need an even perimeter.) -/
theorem zero_in_hyper_iff (p : pile) : in_hyper p zero ↔ tri p.pos p.neg p.plec := by
  have h := hyper_pos_iff p (le_refl 0)
  rw [of_zero] at h
  rw [h]; simp only [sub_zero, tri]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have := h.1; have := h.2.1; have := h.2.2
    nlinarith [h.2.1, h.2.2]

/-! ### the ball picture -/

/-- the tree distance on the tripod: along a ray it's the difference of sizes,
    across rays you walk through 0 -/
noncomputable def tdist (x y : num) : ℝ :=
  if x.1 = y.1 ∨ x.2 = 0 ∨ y.2 = 0 then |x.2 - y.2| else x.2 + y.2

theorem tdist_of (s : sign) (r b : ℝ) :
    tdist (of s r) (of .pos b) = if s = .pos ∨ r = 0 ∨ b = 0 then |r - b| else r + b := by
  unfold tdist of
  by_cases hr : r = 0 <;> by_cases hb : b = 0 <;> simp [hr, hb]

/-- **The ball theorem, real sizes.** With + as the biggest total (any other order
    is the same after renaming rays), the hypersum is the closed ball of radius
    = smallest total around Balance = +(pos − neg). No parity condition. -/
theorem hyper_ball (p : pile) (hp : p.ok) (h1 : p.plec ≤ p.neg) (h2 : p.neg ≤ p.pos)
    (s : sign) {r : ℝ} (hr : 0 ≤ r) :
    in_hyper p (of s r) ↔ tdist (of s r) (of .pos (p.pos - p.neg)) ≤ p.plec := by
  obtain ⟨hP, hN, hQ⟩ := hp
  rw [tdist_of]
  cases s
  · rw [hyper_pos_iff p hr]; simp only [true_or, if_true, tri, abs_sub_le_iff]
    constructor
    · rintro ⟨a, b, c, d⟩; constructor <;> linarith
    · rintro ⟨a, b⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [hyper_neg_iff p hr]; simp only [tri, reduceCtorEq, false_or]
    by_cases hr0 : r = 0
    · subst hr0; simp only [true_or, if_true, zero_sub, abs_neg]
      rw [abs_of_nonneg (by linarith)]
      constructor
      · rintro ⟨a, b, c, d⟩; linarith
      · intro a; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · by_cases hb0 : p.pos - p.neg = 0
      · simp only [hb0, or_true, if_true, sub_zero, abs_of_nonneg hr]
        constructor
        · rintro ⟨a, b, c, d⟩; linarith
        · intro a; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simp only [hr0, hb0, or_self, if_false]
        constructor
        · rintro ⟨a, b, c, d⟩; linarith
        · intro a; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [hyper_plec_iff p hr]; simp only [tri, reduceCtorEq, false_or]
    by_cases hr0 : r = 0
    · subst hr0; simp only [true_or, if_true, zero_sub, abs_neg]
      rw [abs_of_nonneg (by linarith)]
      constructor
      · rintro ⟨a, b, c, d⟩; linarith
      · intro a; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · by_cases hb0 : p.pos - p.neg = 0
      · simp only [hb0, or_true, if_true, sub_zero, abs_of_nonneg hr]
        constructor
        · rintro ⟨a, b, c, d⟩; linarith
        · intro a; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simp only [hr0, hb0, or_self, if_false]
        constructor
        · rintro ⟨a, b, c, d⟩; linarith
        · intro a; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Balance -/

/-- Balance: knock the smallest total off all three, then combine what's left -/
noncomputable def balance (p : pile) : num :=
  let m := min p.pos (min p.neg p.plec)
  (of .pos (p.pos - m) ⊙ of .neg (p.neg - m)) ⊙ of .plec (p.plec - m)

theorem balance_sorted (p : pile) (h1 : p.plec ≤ p.neg) (h2 : p.neg ≤ p.pos) :
    balance p = of .pos (p.pos - p.neg) := by
  have hm : min p.pos (min p.neg p.plec) = p.plec := by
    rw [min_eq_right h1, min_eq_right (h1.trans h2)]
  simp only [balance, hm, sub_self, of_zero]
  rw [comb_of _ _ (by linarith) (by linarith)]
  simp only [reduceCtorEq, if_false]
  rw [if_pos (by linarith), comb_zero (valid_of _ (by linarith))]
  congr 1; ring

/-- **Balance is always in the hypersum over the reals.** (Over the integers only
    when the smallest total is even, see `pleccative.balance_iff`.) -/
theorem balance_in_hyper (p : pile) (hp : p.ok) (h1 : p.plec ≤ p.neg) (h2 : p.neg ≤ p.pos) :
    in_hyper p (balance p) := by
  rw [balance_sorted p h1 h2, hyper_ball p hp h1 h2 _ (by linarith), tdist_of]
  simp [hp.2.2]

/-- the half-unit example that breaks Balance on the integers is fine here -/
example : in_hyper ⟨2, 1, 1⟩ (of .pos 1) := by
  rw [hyper_pos_iff _ zero_le_one]; norm_num [tri]

/-- **Balance is the only fair single-valued combination** (real version).
    If a rule only looks at the totals, ignores three-way cancellation, and
    gives the ordinary answer when a sign is missing, it is Balance. -/
theorem balance_unique (f : pile → num)
    (h3 : ∀ a b c t : ℝ, 0 ≤ t → f ⟨a + t, b + t, c + t⟩ = f ⟨a, b, c⟩)
    (h2 : ∀ a b c : ℝ, (a = 0 ∨ b = 0 ∨ c = 0) →
      f ⟨a, b, c⟩ = (of .pos a ⊙ of .neg b) ⊙ of .plec c) :
    ∀ p : pile, p.ok → f p = balance p := by
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩
  set m := min a (min b c) with hm
  have hm0 : 0 ≤ m := le_min ha (le_min hb hc)
  have e : (⟨a, b, c⟩ : pile) = ⟨(a - m) + m, (b - m) + m, (c - m) + m⟩ := by
    simp only [sub_add_cancel]
  calc f ⟨a, b, c⟩ = f ⟨(a - m) + m, (b - m) + m, (c - m) + m⟩ := congrArg f e
    _ = f ⟨a - m, b - m, c - m⟩ := h3 _ _ _ _ hm0
    _ = balance ⟨a, b, c⟩ := h2 _ _ _ ?_
  rcases min_choice a (min b c) with h | h
  · left; rw [hm, h]; ring
  · rcases min_choice b c with h' | h'
    · right; left; rw [hm, h, h']; ring
    · right; right; rw [hm, h, h']; ring

/-! ### every bracketing lands in the hypersum, and every point is reached -/

theorem ray_pile_add (s : sign) (a b : ℝ) : ray_pile s a + ray_pile s b = ray_pile s (a + b) := by
  cases s <;> apply pile.ext' <;> simp [ray_pile]

/-- one ⊙ step is a legal annihilation -/
theorem pair_in_hyper (s t : sign) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    in_hyper (raw (of s a) + raw (of t b)) (of s a ⊙ of t b) := by
  rw [comb_of s t ha hb]
  simp only [raw_of]
  split_ifs with hst hba
  · subst hst; rw [ray_pile_add]
    exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by simp, by simp, by simp⟩
  · cases s <;> cases t <;> simp only [reduceCtorEq, not_true_eq_false] at hst <;>
      first
      | (rw [hyper_pos_iff _ (by linarith)]; simp [ray_pile, tri]; constructor <;> linarith)
      | (rw [hyper_neg_iff _ (by linarith)]; simp [ray_pile, tri]; constructor <;> linarith)
      | (rw [hyper_plec_iff _ (by linarith)]; simp [ray_pile, tri]; constructor <;> linarith)
      | (rw [hyper_pos_iff _ (by linarith)]; simp [ray_pile, tri]; linarith)
      | (rw [hyper_neg_iff _ (by linarith)]; simp [ray_pile, tri]; linarith)
      | (rw [hyper_plec_iff _ (by linarith)]; simp [ray_pile, tri]; linarith)
  · cases s <;> cases t <;> simp only [reduceCtorEq, not_true_eq_false] at hst <;>
      first
      | (rw [hyper_pos_iff _ (by linarith)]; simp [ray_pile, tri]; constructor <;> linarith)
      | (rw [hyper_neg_iff _ (by linarith)]; simp [ray_pile, tri]; constructor <;> linarith)
      | (rw [hyper_plec_iff _ (by linarith)]; simp [ray_pile, tri]; constructor <;> linarith)
      | (rw [hyper_pos_iff _ (by linarith)]; simp [ray_pile, tri]; linarith)
      | (rw [hyper_neg_iff _ (by linarith)]; simp [ray_pile, tri]; linarith)
      | (rw [hyper_plec_iff _ (by linarith)]; simp [ray_pile, tri]; linarith)

/-- hypersums compose: if p can become x and q can become y, then p + q can become x ⊙ y -/
theorem hyper_comb {p q : pile} {x y : num} (hx : valid x) (hy : valid y)
    (hpx : in_hyper p x) (hqy : in_hyper q y) : in_hyper (p + q) (x ⊙ y) := by
  have hpair := pair_in_hyper x.1 y.1 hx.1 hy.1
  rw [eq_of_valid hx, eq_of_valid hy] at hpair
  obtain ⟨u, v, w, hu, hv, hw, e1, e2, e3⟩ := hpx
  obtain ⟨u', v', w', hu', hv', hw', f1, f2, f3⟩ := hqy
  obtain ⟨u'', v'', w'', hu'', hv'', hw'', g1, g2, g3⟩ := hpair
  simp only [pile.add_pos', pile.add_neg', pile.add_plec'] at g1 g2 g3
  refine ⟨u + u' + u'', v + v' + v'', w + w' + w'', by linarith, by linarith, by linarith,
    ?_, ?_, ?_⟩ <;> simp only [pile.add_pos', pile.add_neg', pile.add_plec'] <;> linarith

/-- a bracketing: a binary tree with numbers at the leaves -/
inductive tree where
  | leaf : sign → ℝ → tree
  | node : tree → tree → tree

namespace tree

noncomputable def eval : tree → num
  | leaf s a => of s a
  | node l r => l.eval ⊙ r.eval

def totals : tree → pile
  | leaf s a => ray_pile s a
  | node l r => l.totals + r.totals

/-- all leaves have size ≥ 0 -/
def ok : tree → Prop
  | leaf _ a => 0 ≤ a
  | node l r => l.ok ∧ r.ok

theorem eval_valid : ∀ t : tree, t.ok → valid t.eval
  | leaf _ _, h => valid_of _ h
  | node l r, ⟨hl, hr⟩ => valid_comb (eval_valid l hl) (eval_valid r hr)

end tree

/-- **Soundness**: every bracketing of every list evaluates into the hypersum of
    its totals. So the hypersum contains every answer any order of operations gives. -/
theorem sound : ∀ t : tree, t.ok → in_hyper t.totals t.eval
  | .leaf s a, h => by
      show in_hyper (ray_pile s a) (of s a)
      exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by simp, by simp, by simp⟩
  | .node l r, ⟨hl, hr⟩ =>
      hyper_comb (tree.eval_valid l hl) (tree.eval_valid r hr) (sound l hl) (sound r hr)

/-- two opposite numbers of the same size, cancelling -/
def clash (s t : sign) (a : ℝ) : tree := .node (.leaf s a) (.leaf t a)

/-- **Completeness**: every point of the hypersum is the value of some bracketing
    of a list with exactly those totals. Over the reals you don't need to break
    anything into units first. -/
theorem complete {p : pile} {x : num} (hx : valid x) (h : in_hyper p x) :
    ∃ t : tree, t.ok ∧ t.totals = p ∧ t.eval = x := by
  obtain ⟨u, v, w, hu, hv, hw, e1, e2, e3⟩ := h
  refine ⟨.node (.node (.node (clash .pos .neg u) (clash .pos .plec v)) (clash .neg .plec w))
    (.leaf x.1 x.2), ⟨⟨⟨⟨hu, hu⟩, ⟨hv, hv⟩⟩, ⟨hw, hw⟩⟩, hx.1⟩, ?_, ?_⟩
  · apply pile.ext' <;>
      simp only [tree.totals, clash, pile.add_pos', pile.add_neg', pile.add_plec', ray_pile] <;>
      obtain ⟨s, a⟩ := x <;> cases s <;> simp_all [raw, ray_pile] <;> linarith
  · simp only [tree.eval, clash]
    rw [of_cancel (by decide) hu, of_cancel (by decide) hv, of_cancel (by decide) hw,
      zero_comb valid_zero, zero_comb valid_zero, eq_of_valid hx, zero_comb hx]

end pleccative_real
