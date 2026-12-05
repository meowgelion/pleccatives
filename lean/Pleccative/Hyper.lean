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
import Pleccative.Parity

set_option linter.unusedSimpArgs false

namespace Pleccative
open Arms

/-- running totals on each ray -/
structure Pile where
  pos  : Nat
  neg  : Nat
  plec : Nat
  deriving DecidableEq, Repr

namespace Pile

instance : Add Pile := ⟨fun a b => ⟨a.pos + b.pos, a.neg + b.neg, a.plec + b.plec⟩⟩

@[simp] theorem add_pos (a b : Pile) : (a + b).pos = a.pos + b.pos := rfl
@[simp] theorem add_neg (a b : Pile) : (a + b).neg = a.neg + b.neg := rfl
@[simp] theorem add_plec (a b : Pile) : (a + b).plec = a.plec + b.plec := rfl

theorem ext' {a b : Pile} (h1 : a.pos = b.pos) (h2 : a.neg = b.neg) (h3 : a.plec = b.plec) :
    a = b := by
  cases a; cases b; simp_all

end Pile

/-- put a single number on a pile -/
def raw : Arms → Pile
  | zero          => ⟨0, 0, 0⟩
  | ray .pos k    => ⟨k + 1, 0, 0⟩
  | ray .neg k    => ⟨0, k + 1, 0⟩
  | ray .plec k   => ⟨0, 0, k + 1⟩

@[simp] theorem raw_of_pos (n : Nat) : raw (of .pos n) = ⟨n, 0, 0⟩ := by cases n <;> rfl
@[simp] theorem raw_of_neg (n : Nat) : raw (of .neg n) = ⟨0, n, 0⟩ := by cases n <;> rfl
@[simp] theorem raw_of_plec (n : Nat) : raw (of .plec n) = ⟨0, 0, n⟩ := by cases n <;> rfl

/-- `InHyper p x`: the pile p can be annihilated down to x.
    u = amount cancelled between + and −, v between + and |, w between − and |. -/
def InHyper (p : Pile) (x : Arms) : Prop :=
  ∃ u v w : Nat,
    p.pos  = (raw x).pos  + u + v ∧
    p.neg  = (raw x).neg  + u + w ∧
    p.plec = (raw x).plec + v + w

/-- three lengths make a (possibly flat) triangle -/
def Tri (a b c : Nat) : Prop := a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

/-! ### The triangle picture -/

theorem hyper_pos_iff (p : Pile) (r : Nat) :
    InHyper p (of .pos r) ↔
      r ≤ p.pos ∧ Tri (p.pos - r) p.neg p.plec ∧ (p.pos - r + p.neg + p.plec) % 2 = 0 := by
  constructor
  · rintro ⟨u, v, w, h1, h2, h3⟩
    simp at h1 h2 h3
    refine ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨hr, ⟨t1, t2, t3⟩, hpar⟩
    refine ⟨(p.pos - r + p.neg - p.plec) / 2, (p.pos - r + p.plec - p.neg) / 2,
            (p.neg + p.plec - (p.pos - r)) / 2, ?_, ?_, ?_⟩ <;> simp <;> omega

theorem hyper_neg_iff (p : Pile) (r : Nat) :
    InHyper p (of .neg r) ↔
      r ≤ p.neg ∧ Tri p.pos (p.neg - r) p.plec ∧ (p.pos + (p.neg - r) + p.plec) % 2 = 0 := by
  constructor
  · rintro ⟨u, v, w, h1, h2, h3⟩
    simp at h1 h2 h3
    refine ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨hr, ⟨t1, t2, t3⟩, hpar⟩
    refine ⟨(p.pos + (p.neg - r) - p.plec) / 2, (p.pos + p.plec - (p.neg - r)) / 2,
            ((p.neg - r) + p.plec - p.pos) / 2, ?_, ?_, ?_⟩ <;> simp <;> omega

theorem hyper_plec_iff (p : Pile) (r : Nat) :
    InHyper p (of .plec r) ↔
      r ≤ p.plec ∧ Tri p.pos p.neg (p.plec - r) ∧ (p.pos + p.neg + (p.plec - r)) % 2 = 0 := by
  constructor
  · rintro ⟨u, v, w, h1, h2, h3⟩
    simp at h1 h2 h3
    refine ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨hr, ⟨t1, t2, t3⟩, hpar⟩
    refine ⟨(p.pos + p.neg - (p.plec - r)) / 2, (p.pos + (p.plec - r) - p.neg) / 2,
            (p.neg + (p.plec - r) - p.pos) / 2, ?_, ?_, ?_⟩ <;> simp <;> omega

/-- **A pile can vanish completely iff its three totals form a triangle**
    (with even perimeter, since we're on the integers). -/
theorem zero_in_hyper_iff (p : Pile) :
    InHyper p zero ↔ Tri p.pos p.neg p.plec ∧ (p.pos + p.neg + p.plec) % 2 = 0 := by
  have h := hyper_pos_iff p 0
  simp only [of_zero, Nat.sub_zero, Nat.zero_le, true_and] at h
  exact h

/-! ### Every bracketing lands in the hypersum -/

/-- one ⊙ step is a legal annihilation -/
theorem pair_in_hyper (x y : Arms) : InHyper (raw x + raw y) (x ⊙ y) := by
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
theorem hyper_comb {p q : Pile} {x y : Arms} (hx : InHyper p x) (hy : InHyper q y) :
    InHyper (p + q) (x ⊙ y) := by
  obtain ⟨u1, v1, w1, a1, a2, a3⟩ := hx
  obtain ⟨u2, v2, w2, b1, b2, b3⟩ := hy
  obtain ⟨u3, v3, w3, c1, c2, c3⟩ := pair_in_hyper x y
  simp at c1 c2 c3
  exact ⟨u1 + u2 + u3, v1 + v2 + v3, w1 + w2 + w3, by simp; omega, by simp; omega,
    by simp; omega⟩

/-- expressions: numbers combined with ⊙ in some bracketing and order -/
inductive Tree where
  | leaf : Arms → Tree
  | node : Tree → Tree → Tree
  deriving Repr

namespace Tree

def eval : Tree → Arms
  | leaf x   => x
  | node l r => eval l ⊙ eval r

/-- the totals of all the leaves -/
def pile : Tree → Pile
  | leaf x   => raw x
  | node l r => pile l + pile r

/-- every leaf is zero or a unit (±1 or |1) -/
def Atomic : Tree → Prop
  | leaf x   => x.mag ≤ 1
  | node l r => Atomic l ∧ Atomic r

end Tree

theorem raw_in_hyper (x : Arms) : InHyper (raw x) x := ⟨0, 0, 0, by simp⟩

/-- **Soundness.** However you bracket and order things, the answer is in the
    hypersum of the totals. -/
theorem sound (t : Tree) : InHyper t.pile t.eval := by
  induction t with
  | leaf x => exact raw_in_hyper x
  | node l r ihl ihr => exact hyper_comb ihl ihr

/-! ### ...and every element of the hypersum is some bracketing (after splitting) -/

/-- n copies of the unit on ray s, combined left to right -/
def units (s : Sign) : Nat → Tree
  | 0     => .leaf zero
  | n + 1 => .node (units s n) (.leaf (of s 1))

theorem units_eval (s : Sign) (n : Nat) : (units s n).eval = of s n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [units, Tree.eval, ih]; exact of_add s n 1

theorem units_pile (s : Sign) (n : Nat) : (units s n).pile = raw (of s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [units, Tree.pile, ih]
    cases s <;> apply Pile.ext' <;> simp

theorem units_atomic (s : Sign) (n : Nat) : (units s n).Atomic := by
  induction n with
  | zero => simp [units, Tree.Atomic, mag]
  | succ n ih => exact ⟨ih, by simp [Tree.Atomic]⟩

/-- n units of s against n units of t: they cancel -/
def clash (s t : Sign) (n : Nat) : Tree := .node (units s n) (units t n)

theorem clash_eval {s t : Sign} (h : s ≠ t) (n : Nat) : (clash s t n).eval = zero := by
  simp only [clash, Tree.eval, units_eval]; exact of_cancel h n

/-- **Completeness.** If the pile p can annihilate down to x, then some
    expression built from unit pieces with exactly those totals evaluates to x. -/
theorem complete {p : Pile} {x : Arms} (h : InHyper p x) :
    ∃ t : Tree, t.Atomic ∧ t.pile = p ∧ t.eval = x := by
  obtain ⟨u, v, w, h1, h2, h3⟩ := h
  refine ⟨.node (.node (.node (clash .pos .neg u) (clash .pos .plec v)) (clash .neg .plec w))
            (units x.sgn x.mag), ?_, ?_, ?_⟩
  · exact ⟨⟨⟨⟨units_atomic _ _, units_atomic _ _⟩, ⟨units_atomic _ _, units_atomic _ _⟩⟩,
      ⟨units_atomic _ _, units_atomic _ _⟩⟩, units_atomic _ _⟩
  · simp only [Tree.pile, clash, units_pile, of_sgn_mag]
    apply Pile.ext' <;> simp <;> omega
  · simp only [Tree.eval, clash_eval (by decide : Sign.pos ≠ .neg),
      clash_eval (by decide : Sign.pos ≠ .plec), clash_eval (by decide : Sign.neg ≠ .plec),
      units_eval, of_sgn_mag, zero_comb]

/-! ### Two rays: one answer. Three rays: many. -/

theorem two_rays_single {p : Pile} (hq : p.plec = 0) {x y : Arms}
    (hx : InHyper p x) (hy : InHyper p y) : x = y := by
  rw [← of_sgn_mag x, ← of_sgn_mag y] at *
  generalize x.sgn = s at *; generalize y.sgn = t at *
  generalize x.mag = m at *; generalize y.mag = n at *
  obtain ⟨u1, v1, w1, a1, a2, a3⟩ := hx
  obtain ⟨u2, v2, w2, b1, b2, b3⟩ := hy
  rw [of_eq_of]
  cases s <;> cases t <;> simp at a1 a2 a3 b1 b2 b3 <;> simp <;> omega

/-- the pile (+1, −1, |1) can become +1, −1 or |1 -/
example : InHyper ⟨1, 1, 1⟩ (P 1) ∧ InHyper ⟨1, 1, 1⟩ (N 1) ∧ InHyper ⟨1, 1, 1⟩ (Q 1) :=
  ⟨⟨0, 0, 1, rfl, rfl, rfl⟩, ⟨0, 1, 0, rfl, rfl, rfl⟩, ⟨1, 0, 0, rfl, rfl, rfl⟩⟩

/-- the hypersum is not just "the bracketings of what you started with":
    (+3, −4, |5) can vanish (3, 4, 5 is a triangle!) but none of the
    three ways to bracket those three numbers gives 0. -/
example : InHyper ⟨3, 4, 5⟩ zero := ⟨1, 2, 3, rfl, rfl, rfl⟩
example : (P 3 ⊙ N 4) ⊙ Q 5 = Q 4 ∧ (P 3 ⊙ Q 5) ⊙ N 4 = N 2 ∧ (N 4 ⊙ Q 5) ⊙ P 3 = P 2 := by
  decide

/-! ### The compendium's three-input rules, seen as hypersum picks

Write the totals so that + is the biggest: pos ≥ neg ≥ plec (any other order
is the same up to renaming rays). -/

/-- Tug: the big one fights the other two together -/
theorem tug_in_hyper (p : Pile) (h : p.neg + p.plec ≤ p.pos) :
    InHyper p (of .pos (p.pos - p.neg - p.plec)) :=
  ⟨p.neg, p.plec, 0, by simp; omega, by simp, by simp⟩

/-- Coalition (when the two small ones together beat the big one):
    answer on the middle ray, size neg + plec − pos -/
theorem coalition_in_hyper (p : Pile) (h1 : p.plec ≤ p.neg) (h2 : p.neg ≤ p.pos)
    (h3 : p.pos ≤ p.neg + p.plec) :
    InHyper p (of .neg (p.neg + p.plec - p.pos)) :=
  ⟨p.pos - p.plec, p.plec, 0, by simp; omega, by simp; omega, by simp⟩

/-- Balance: answer on the biggest ray, size pos − neg. On the integers that's
    reachable exactly when the smallest total is even. (Balance secretly
    cancels the smallest amount off all three rays at once, which costs half
    a unit per pair when that amount is odd.) -/
theorem balance_iff (p : Pile) (h1 : p.plec ≤ p.neg) (h2 : p.neg ≤ p.pos) :
    InHyper p (of .pos (p.pos - p.neg)) ↔ p.plec % 2 = 0 := by
  rw [hyper_pos_iff]
  constructor
  · rintro ⟨_, _, h⟩; omega
  · intro h; exact ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega⟩

example : ¬ InHyper ⟨2, 1, 1⟩ (P 1) := by
  rw [hyper_pos_iff]; simp [Tri]

/-! ### The ball picture

The tripod is a tree, so it has a natural distance: along a ray it's the
difference of sizes, across rays you have to walk through 0, so it's the sum.

Headline: **the hypersum is a ball.** Its center is the Balance answer and its
radius is the smallest total. (On the integers, only the points at distance
≡ radius mod 2, i.e. exactly where a walk of `radius` unit steps starting at
the center can end up.) -/

def tdist (x y : Arms) : Nat :=
  if x.sgn = y.sgn ∨ x.mag = 0 ∨ y.mag = 0 then (x.mag - y.mag) + (y.mag - x.mag)
  else x.mag + y.mag

theorem tdist_of_pos (s : Sign) (r B : Nat) :
    tdist (of s r) (of .pos B) =
      if s = .pos ∨ r = 0 ∨ B = 0 then (r - B) + (B - r) else r + B := by
  unfold tdist
  by_cases hr : r = 0
  · subst hr; simp
  · by_cases hB : B = 0
    · subst hB; simp
    · rw [sgn_of (by omega : 0 < r), sgn_of (by omega : 0 < B)]
      simp [hr, hB]

/-- **The ball theorem** (written with + as the biggest total; any other order
    is the same after renaming the rays). -/
theorem hyper_ball (p : Pile) (h1 : p.plec ≤ p.neg) (h2 : p.neg ≤ p.pos) (x : Arms) :
    InHyper p x ↔
      tdist x (of .pos (p.pos - p.neg)) ≤ p.plec ∧
      tdist x (of .pos (p.pos - p.neg)) % 2 = p.plec % 2 := by
  rw [← of_sgn_mag x, tdist_of_pos]
  generalize x.sgn = s; generalize x.mag = r
  cases s
  · rw [hyper_pos_iff]; simp only [Tri, true_or, if_true]; omega
  · rw [hyper_neg_iff]; simp only [Tri, reduceCtorEq, false_or]
    by_cases hr : r = 0 <;> by_cases hB : p.pos - p.neg = 0 <;> simp [hr, hB] <;> omega
  · rw [hyper_plec_iff]; simp only [Tri, reduceCtorEq, false_or]
    by_cases hr : r = 0 <;> by_cases hB : p.pos - p.neg = 0 <;> simp [hr, hB] <;> omega

end Pleccative
