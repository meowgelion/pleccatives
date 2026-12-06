/-
  compendium model S: sign-reversing arithmetic (partially specified)

  ordinary numbers plus a ray of pleccatives |a (a > 0), with |0 = 0.
    |a + |b = |(a+b)          |a − |b = |b − |a = |(|a−b|)
    |a + b = a + |b = −(a+b)  |a − b = a − |b = b − a        (a, b > 0)
    |a × |b = |(ab)   a × |b = |a × b = −ab   (−a) × |b = |a × (−b) = ab
  mixed negative + pleccative addition is not specified. we model unspecified
  cases as `none`.

  verdict: the specified part is consistent and every stated property and
  counterexample is confirmed. stronger: the failures (no identity, non-assoc
  ×, non-assoc +, non-distributive) use only specified cases, so NO way of
  filling in the gaps can repair them (`no_completion_associative` etc).
-/
import pleccative.models.model_o

namespace pleccative.model_s

inductive snum where
  | r : Int → snum        -- ordinary number
  | q : Nat → snum        -- q k is the pleccative |(k+1)
  deriving DecidableEq, Repr

/-- |a for a ≥ 0 (|0 = 0) -/
def pq (a : Nat) : snum := if a = 0 then .r 0 else .q (a - 1)

def add : snum → snum → Option snum
  | .r x, .r y => some (.r (x + y))
  | .q a, .q b => some (pq (a + 1 + b + 1))
  | .q a, .r y => if y > 0 then some (.r (-((a + 1 : Int) + y))) else if y = 0 then some (.q a) else none
  | .r x, .q b => if x > 0 then some (.r (-(x + (b + 1 : Int)))) else if x = 0 then some (.q b) else none

def mul : snum → snum → Option snum
  | .r x, .r y => some (.r (x * y))
  | .q a, .q b => some (pq ((a + 1) * (b + 1)))
  | .q a, .r y => some (.r (-((a + 1 : Int) * y)))
  | .r x, .q b => some (.r (-(x * (b + 1 : Int))))

theorem add_comm (x y : snum) : add x y = add y x := by
  cases x <;> cases y <;> simp only [add] <;> (repeat' split) <;> simp_all <;>
    first | omega | (congr 2; omega) | (unfold pq; congr 1 <;> omega) | skip

theorem mul_comm (x y : snum) : mul x y = mul y x := by
  cases x <;> cases y <;> simp only [mul] <;> first | rfl | (simp; grind) | (congr 2; grind)

/-- the compendium's counterexamples -/
theorem counterexamples :
    mul (.q 0) (.r 1) = some (.r (-1)) ∧                                  -- +1 × |1 = −1: no identity
    (mul (.q 0) (.q 0)).bind (mul · (.r 1)) = some (.r (-1)) ∧             -- (|1×|1)×1 = −1
    (mul (.q 0) (.r 1)).bind (mul (.q 0)) = some (.r 1) ∧                  -- |1×(|1×1) = +1
    (add (.r 1) (.q 0)).bind (mul (.r (-1))) = some (.r 2) ∧               -- (−1)×(1+|1) = 2
    (add (.q 0) (.r 1)).bind (add · (.r 1)) = some (.r (-1)) ∧             -- (|1+1)+1 = −1
    (add (.r 1) (.r 1)).bind (add (.q 0)) = some (.r (-3)) := by           -- |1+(1+1) = −3
  decide

/-- any total operations that agree with the specified cases -/
def extends_add (f : snum → snum → snum) : Prop := ∀ x y z, add x y = some z → f x y = z
def extends_mul (f : snum → snum → snum) : Prop := ∀ x y z, mul x y = some z → f x y = z

theorem no_completion_associative_add (f : snum → snum → snum) (h : extends_add f) :
    ¬ ∀ x y z, f (f x y) z = f x (f y z) := by
  intro ha
  have := ha (.q 0) (.r 1) (.r 1)
  rw [h _ _ _ (by decide : add (.q 0) (.r 1) = some (.r (-2))),
      h _ _ _ (by decide : add (.r (-2)) (.r 1) = some (.r (-1))),
      h _ _ _ (by decide : add (.r 1) (.r 1) = some (.r 2)),
      h _ _ _ (by decide : add (.q 0) (.r 2) = some (.r (-3)))] at this
  exact absurd this (by decide)

theorem no_completion_associative_mul (f : snum → snum → snum) (h : extends_mul f) :
    ¬ ∀ x y z, f (f x y) z = f x (f y z) := by
  intro ha
  have := ha (.q 0) (.q 0) (.r 1)
  rw [h _ _ _ (by decide : mul (.q 0) (.q 0) = some (.q 0)),
      h _ _ _ (by decide : mul (.q 0) (.r 1) = some (.r (-1))),
      h _ _ _ (by decide : mul (.q 0) (.r (-1)) = some (.r 1))] at this
  exact absurd this (by decide)

theorem no_completion_distributive (f g : snum → snum → snum) (ha : extends_add f) (hm : extends_mul g) :
    ¬ ∀ x y z, g x (f y z) = f (g x y) (g x z) := by
  intro hd
  have := hd (.r (-1)) (.r 1) (.q 0)
  rw [ha _ _ _ (by decide : add (.r 1) (.q 0) = some (.r (-2))),
      hm _ _ _ (by decide : mul (.r (-1)) (.r (-2)) = some (.r 2)),
      hm _ _ _ (by decide : mul (.r (-1)) (.r 1) = some (.r (-1))),
      hm _ _ _ (by decide : mul (.r (-1)) (.q 0) = some (.r 1)),
      ha _ _ _ (by decide : add (.r (-1)) (.r 1) = some (.r 0))] at this
  exact absurd this (by decide)

theorem no_completion_identity (g : snum → snum → snum) (hm : extends_mul g) :
    ¬ ∃ e, ∀ x, g e x = x := by
  intro ⟨e, he⟩
  cases e with
  | r y =>
    have h1 := he (.q 0)
    rw [hm _ _ _ (rfl : mul (.r y) (.q 0) = some (.r (-(y * (0 + 1 : Int)))))] at h1
    exact absurd h1 (by simp)
  | q a =>
    have h1 := he (.r 1)
    rw [hm _ _ _ (rfl : mul (.q a) (.r 1) = some (.r (-((a + 1 : Int) * 1))))] at h1
    simp at h1; omega

/-- |1 is a local identity on the pleccative ray, and |a/|a is |1, not +1 -/
example (a : Nat) : mul (.q 0) (.q a) = some (.q a) := by simp [mul, pq]

/-- the unspecified cases: a negative number plus a pleccative -/
example : add (.r (-1)) (.q 0) = none := by decide

end pleccative.model_s
