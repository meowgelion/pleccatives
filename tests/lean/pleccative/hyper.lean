/-
  Hyperaddition.

  Idea: don't add two numbers at a time. Throw everything on a pile, keep a
  running total for each ray, and only at the end ask "what can this pile
  turn into?" A pile turns into a number by annihilation: take some amount off
  two different rays at once (that's all ⊙ ever does). When at most one ray is
  left, you've got a number.

  The set of numbers a pile can turn into is its *hypersum*. It only depends on
  the three totals, so brackets and order can't matter by construction.

  Main facts proved here (integer sizes):
  * `hyper_iff`: x is in the hypersum of (P, N, Q) exactly when, after
    taking x off its own ray, the three totals are the sides of a triangle
    (possibly flat), with even perimeter.
  * `sound`: every bracketing of every list evaluates into the hypersum
    of its totals.
  * `complete`: if you're allowed to break numbers into units first, every
    element of the hypersum is the value of some bracketing.
  * with only two rays in play the hypersum is a single number (`two_rays_single`);
    with three it usually isn't.
  * Tug and Coalition from the compendium always land in the hypersum. Balance
    lands in it over the reals, but over the integers only when the smallest
    total is even (`balance_iff`). Fun parity surprise.
-/
import pleccative.parity

set_option linter.unusedSimpArgs false

namespace pleccative
open arms

/-- running totals on each ray -/
structure pile where
  pos  : Nat
  neg  : Nat
  plec : Nat
  deriving DecidableEq, Repr

namespace pile

instance : Add pile := ⟨fun a b => ⟨a.pos + b.pos, a.neg + b.neg, a.plec + b.plec⟩⟩

@[simp] theorem add_pos (a b : pile) : (a + b).pos = a.pos + b.pos := rfl
@[simp] theorem add_neg (a b : pile) : (a + b).neg = a.neg + b.neg := rfl
@[simp] theorem add_plec (a b : pile) : (a + b).plec = a.plec + b.plec := rfl

theorem ext' {a b : pile} (h1 : a.pos = b.pos) (h2 : a.neg = b.neg) (h3 : a.plec = b.plec) :
    a = b := by
  cases a; cases b; simp_all

end pile

/-- put a single number on a pile -/
def raw : arms → pile
  | zero          => ⟨0, 0, 0⟩
  | ray .pos k    => ⟨k + 1, 0, 0⟩
  | ray .neg k    => ⟨0, k + 1, 0⟩
  | ray .plec k   => ⟨0, 0, k + 1⟩

@[simp] theorem raw_of_pos (n : Nat) : raw (of .pos n) = ⟨n, 0, 0⟩ := by cases n <;> rfl
@[simp] theorem raw_of_neg (n : Nat) : raw (of .neg n) = ⟨0, n, 0⟩ := by cases n <;> rfl
@[simp] theorem raw_of_plec (n : Nat) : raw (of .plec n) = ⟨0, 0, n⟩ := by cases n <;> rfl

/-- `in_hyper p x`: the pile p can be annihilated down to x.
    u = amount cancelled between + and −, v between + and |, w between − and |. -/
def in_hyper (p : pile) (x : arms) : Prop :=
  ∃ u v w : Nat,
    p.pos  = (raw x).pos  + u + v ∧
    p.neg  = (raw x).neg  + u + w ∧
    p.plec = (raw x).plec + v + w

/-- three lengths make a (possibly flat) triangle -/
def tri (a b c : Nat) : Prop := a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

/-! ### The triangle picture -/

theorem hyper_pos_iff (p : pile) (r : Nat) :
    in_hyper p (of .pos r) ↔
      r ≤ p.pos ∧ tri (p.pos - r) p.neg p.plec ∧ (p.pos - r + p.neg + p.plec) % 2 = 0 := by
  constructor
  · rintro ⟨u, v, w, h1, h2, h3⟩
    simp at h1 h2 h3
    refine ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨hr, ⟨t1, t2, t3⟩, hpar⟩
    refine ⟨(p.pos - r + p.neg - p.plec) / 2, (p.pos - r + p.plec - p.neg) / 2,
            (p.neg + p.plec - (p.pos - r)) / 2, ?_, ?_, ?_⟩ <;> simp <;> omega

theorem hyper_neg_iff (p : pile) (r : Nat) :
    in_hyper p (of .neg r) ↔
      r ≤ p.neg ∧ tri p.pos (p.neg - r) p.plec ∧ (p.pos + (p.neg - r) + p.plec) % 2 = 0 := by
  constructor
  · rintro ⟨u, v, w, h1, h2, h3⟩
    simp at h1 h2 h3
    refine ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨hr, ⟨t1, t2, t3⟩, hpar⟩
    refine ⟨(p.pos + (p.neg - r) - p.plec) / 2, (p.pos + p.plec - (p.neg - r)) / 2,
            ((p.neg - r) + p.plec - p.pos) / 2, ?_, ?_, ?_⟩ <;> simp <;> omega

theorem hyper_plec_iff (p : pile) (r : Nat) :
    in_hyper p (of .plec r) ↔
      r ≤ p.plec ∧ tri p.pos p.neg (p.plec - r) ∧ (p.pos + p.neg + (p.plec - r)) % 2 = 0 := by
  constructor
  · rintro ⟨u, v, w, h1, h2, h3⟩
    simp at h1 h2 h3
    refine ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨hr, ⟨t1, t2, t3⟩, hpar⟩
    refine ⟨(p.pos + p.neg - (p.plec - r)) / 2, (p.pos + (p.plec - r) - p.neg) / 2,
            (p.neg + (p.plec - r) - p.pos) / 2, ?_, ?_, ?_⟩ <;> simp <;> omega

/-- **A pile can vanish completely iff its three totals form a triangle**
    (with even perimeter, since we're on the integers). -/
theorem zero_in_hyper_iff (p : pile) :
    in_hyper p zero ↔ tri p.pos p.neg p.plec ∧ (p.pos + p.neg + p.plec) % 2 = 0 := by
  have h := hyper_pos_iff p 0
  simp only [of_zero, Nat.sub_zero, Nat.zero_le, true_and] at h
  exact h

/-! ### Every bracketing lands in the hypersum -/

/-- one ⊙ step is a legal annihilation -/
theorem pair_in_hyper (x y : arms) : in_hyper (raw x + raw y) (x ⊙ y) := by
  rw [← of_sgn_mag x, ← of_sgn_mag y, comb_of]
  generalize x.sgn = s; generalize y.sgn = t
  generalize x.mag = m; generalize y.mag = n
  cases s <;> cases t <;> simp only [reduceCtorEq, if_true, if_false] <;>
    (repeat' split) <;>
    first
    | (refine ⟨0, 0, 0, ?_, ?_, ?_⟩ <;> (try simp) <;> omega)
    | (refine ⟨n, 0, 0, ?_, ?_, ?_⟩ <;> (try simp) <;> omega)
    | (refine ⟨m, 0, 0, ?_, ?_, ?_⟩ <;> (try simp) <;> omega)
    | (refine ⟨0, n, 0, ?_, ?_, ?_⟩ <;> (try simp) <;> omega)
    | (refine ⟨0, m, 0, ?_, ?_, ?_⟩ <;> (try simp) <;> omega)
    | (refine ⟨0, 0, n, ?_, ?_, ?_⟩ <;> (try simp) <;> omega)
    | (refine ⟨0, 0, m, ?_, ?_, ?_⟩ <;> (try simp) <;> omega)

/-- annihilations stack: if p reduces to x and q to y, then p + q reduces to x ⊙ y -/
theorem hyper_comb {p q : pile} {x y : arms} (hx : in_hyper p x) (hy : in_hyper q y) :
    in_hyper (p + q) (x ⊙ y) := by
  obtain ⟨u1, v1, w1, a1, a2, a3⟩ := hx
  obtain ⟨u2, v2, w2, b1, b2, b3⟩ := hy
  obtain ⟨u3, v3, w3, c1, c2, c3⟩ := pair_in_hyper x y
  simp at c1 c2 c3
  exact ⟨u1 + u2 + u3, v1 + v2 + v3, w1 + w2 + w3, by simp; omega, by simp; omega,
    by simp; omega⟩

/-- expressions: numbers combined with ⊙ in some bracketing and order -/
inductive tree where
  | leaf : arms → tree
  | node : tree → tree → tree
  deriving Repr

namespace tree

def eval : tree → arms
  | leaf x   => x
  | node l r => eval l ⊙ eval r

/-- the totals of all the leaves -/
def totals : tree → pile
  | leaf x   => raw x
  | node l r => totals l + totals r

/-- every leaf is zero or a unit (±1 or |1) -/
def atomic : tree → Prop
  | leaf x   => x.mag ≤ 1
  | node l r => atomic l ∧ atomic r

end tree

theorem raw_in_hyper (x : arms) : in_hyper (raw x) x := ⟨0, 0, 0, by simp⟩

/-- **Soundness.** However you bracket and order things, the answer is in the
    hypersum of the totals. -/
theorem sound (t : tree) : in_hyper t.totals t.eval := by
  induction t with
  | leaf x => exact raw_in_hyper x
  | node l r ihl ihr => exact hyper_comb ihl ihr

/-! ### ...and every element of the hypersum is some bracketing (after splitting) -/

/-- n copies of the unit on ray s, combined left to right -/
def units (s : sign) : Nat → tree
  | 0     => .leaf zero
  | n + 1 => .node (units s n) (.leaf (of s 1))

theorem units_eval (s : sign) (n : Nat) : (units s n).eval = of s n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [units, tree.eval, ih]; exact of_add s n 1

theorem units_pile (s : sign) (n : Nat) : (units s n).totals = raw (of s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [units, tree.totals, ih]
    cases s <;> apply pile.ext' <;> simp

theorem units_atomic (s : sign) (n : Nat) : (units s n).atomic := by
  induction n with
  | zero => simp [units, tree.atomic, mag]
  | succ n ih => exact ⟨ih, by simp [tree.atomic]⟩

/-- n units of s against n units of t: they cancel -/
def clash (s t : sign) (n : Nat) : tree := .node (units s n) (units t n)

theorem clash_eval {s t : sign} (h : s ≠ t) (n : Nat) : (clash s t n).eval = zero := by
  simp only [clash, tree.eval, units_eval]; exact of_cancel h n

/-- **Completeness.** If the pile p can annihilate down to x, then some
    expression built from unit pieces with exactly those totals evaluates to x. -/
theorem complete {p : pile} {x : arms} (h : in_hyper p x) :
    ∃ t : tree, t.atomic ∧ t.totals = p ∧ t.eval = x := by
  obtain ⟨u, v, w, h1, h2, h3⟩ := h
  refine ⟨.node (.node (.node (clash .pos .neg u) (clash .pos .plec v)) (clash .neg .plec w))
            (units x.sgn x.mag), ?_, ?_, ?_⟩
  · exact ⟨⟨⟨⟨units_atomic _ _, units_atomic _ _⟩, ⟨units_atomic _ _, units_atomic _ _⟩⟩,
      ⟨units_atomic _ _, units_atomic _ _⟩⟩, units_atomic _ _⟩
  · simp only [tree.totals, clash, units_pile, of_sgn_mag]
    apply pile.ext' <;> simp <;> omega
  · simp only [tree.eval, clash_eval (by decide : sign.pos ≠ .neg),
      clash_eval (by decide : sign.pos ≠ .plec), clash_eval (by decide : sign.neg ≠ .plec),
      units_eval, of_sgn_mag, zero_comb]

/-! ### Two rays: one answer. Three rays: many. -/

theorem two_rays_single {p : pile} (hq : p.plec = 0) {x y : arms}
    (hx : in_hyper p x) (hy : in_hyper p y) : x = y := by
  rw [← of_sgn_mag x, ← of_sgn_mag y] at *
  generalize x.sgn = s at *; generalize y.sgn = t at *
  generalize x.mag = m at *; generalize y.mag = n at *
  obtain ⟨u1, v1, w1, a1, a2, a3⟩ := hx
  obtain ⟨u2, v2, w2, b1, b2, b3⟩ := hy
  rw [of_eq_of]
  cases s <;> cases t <;> simp at a1 a2 a3 b1 b2 b3 <;> simp <;> omega

/-- the pile (+1, −1, |1) can become +1, −1 or |1 -/
example : in_hyper ⟨1, 1, 1⟩ (plus 1) ∧ in_hyper ⟨1, 1, 1⟩ (minus 1) ∧ in_hyper ⟨1, 1, 1⟩ (plec 1) :=
  ⟨⟨0, 0, 1, rfl, rfl, rfl⟩, ⟨0, 1, 0, rfl, rfl, rfl⟩, ⟨1, 0, 0, rfl, rfl, rfl⟩⟩

/-- the hypersum is not just "the bracketings of what you started with":
    (+3, −4, |5) can vanish (3, 4, 5 is a triangle!) but none of the
    three ways to bracket those three numbers gives 0. -/
example : in_hyper ⟨3, 4, 5⟩ zero := ⟨1, 2, 3, rfl, rfl, rfl⟩
example : (plus 3 ⊙ minus 4) ⊙ plec 5 = plec 4 ∧ (plus 3 ⊙ plec 5) ⊙ minus 4 = minus 2 ∧ (minus 4 ⊙ plec 5) ⊙ plus 3 = plus 2 := by
  decide

/-! ### The compendium's three-input rules, seen as hypersum picks

Write the totals so that + is the biggest: pos ≥ neg ≥ plec (any other order
is the same up to renaming rays). -/

/-- Tug: the big one fights the other two together -/
theorem tug_in_hyper (p : pile) (h : p.neg + p.plec ≤ p.pos) :
    in_hyper p (of .pos (p.pos - p.neg - p.plec)) :=
  ⟨p.neg, p.plec, 0, by simp; omega, by simp, by simp⟩

/-- Coalition (when the two small ones together beat the big one):
    answer on the middle ray, size neg + plec − pos -/
theorem coalition_in_hyper (p : pile) (h1 : p.plec ≤ p.neg) (h2 : p.neg ≤ p.pos)
    (h3 : p.pos ≤ p.neg + p.plec) :
    in_hyper p (of .neg (p.neg + p.plec - p.pos)) :=
  ⟨p.pos - p.plec, p.plec, 0, by simp; omega, by simp; omega, by simp⟩

/-- Balance: answer on the biggest ray, size pos − neg. On the integers that's
    reachable exactly when the smallest total is even. (Balance secretly
    cancels the smallest amount off all three rays at once, which costs half
    a unit per pair when that amount is odd.) -/
theorem balance_iff (p : pile) (h1 : p.plec ≤ p.neg) (h2 : p.neg ≤ p.pos) :
    in_hyper p (of .pos (p.pos - p.neg)) ↔ p.plec % 2 = 0 := by
  rw [hyper_pos_iff]
  constructor
  · rintro ⟨_, _, h⟩; omega
  · intro h; exact ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega⟩

example : ¬ in_hyper ⟨2, 1, 1⟩ (plus 1) := by
  rw [hyper_pos_iff]; simp [tri]

/-! ### The ball picture

The tripod is a tree, so it has a natural distance: along a ray it's the
difference of sizes, across rays you have to walk through 0, so it's the sum.

Headline: **the hypersum is a ball.** Its center is the Balance answer and its
radius is the smallest total. (On the integers, only the points at distance
≡ radius mod 2, i.e. exactly where a walk of `radius` unit steps starting at
the center can end up.) -/

def tdist (x y : arms) : Nat :=
  if x.sgn = y.sgn ∨ x.mag = 0 ∨ y.mag = 0 then (x.mag - y.mag) + (y.mag - x.mag)
  else x.mag + y.mag

theorem tdist_of_pos (s : sign) (r b : Nat) :
    tdist (of s r) (of .pos b) =
      if s = .pos ∨ r = 0 ∨ b = 0 then (r - b) + (b - r) else r + b := by
  unfold tdist
  by_cases hr : r = 0
  · subst hr; simp
  · by_cases hb0 : b = 0
    · subst hb0; simp
    · rw [sgn_of (by omega : 0 < r), sgn_of (by omega : 0 < b)]
      simp [hr, hb0]

/-- **The ball theorem** (written with + as the biggest total; any other order
    is the same after renaming the rays). -/
theorem hyper_ball (p : pile) (h1 : p.plec ≤ p.neg) (h2 : p.neg ≤ p.pos) (x : arms) :
    in_hyper p x ↔
      tdist x (of .pos (p.pos - p.neg)) ≤ p.plec ∧
      tdist x (of .pos (p.pos - p.neg)) % 2 = p.plec % 2 := by
  rw [← of_sgn_mag x, tdist_of_pos]
  generalize x.sgn = s; generalize x.mag = r
  cases s
  · rw [hyper_pos_iff]; simp only [tri, true_or, if_true]; omega
  · rw [hyper_neg_iff]; simp only [tri, reduceCtorEq, false_or]
    by_cases hr : r = 0 <;> by_cases hb0 : p.pos - p.neg = 0 <;> simp [hr, hb0] <;> omega
  · rw [hyper_plec_iff]; simp only [tri, reduceCtorEq, false_or]
    by_cases hr : r = 0 <;> by_cases hb0 : p.pos - p.neg = 0 <;> simp [hr, hb0] <;> omega

end pleccative
