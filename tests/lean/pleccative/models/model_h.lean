/-
  compendium model H: hierarchical absorption

  ordinary numbers plus a higher ray of pleccatives |b (b > 0).
    x + |b = |b + x = |b  (x ordinary)        |a + |b = |(a+b)
  multiplication (as far as stated): ordinary on numbers, +1 is an identity,
    (−a) × |b = 0 ("extinction"),  0 × |b = 0.
  ordering: every ordinary number < every pleccative, pleccatives by size.

  verdict:
  * addition is a commutative, associative monoid with identity 0, pleccatives
    have no inverses, and it respects the hierarchical order — all proved.
    so H's addition is fine (it's "the integers with an absorbing top layer").
  * the stated multiplication is non-associative and non-distributive, and since
    the counterexamples use only stated rules, no completion fixes that.
  * extinction is not division: (−b)·0 ≠ |a.
  * the infinitesimal layer (+1/|1 = +ε, …) has no arithmetic yet; not formalizable.
-/
import pleccative.models.model_s

namespace pleccative.model_h

inductive hnum where
  | r : Int → hnum     -- ordinary
  | q : Nat → hnum     -- q k is |(k+1)
  deriving DecidableEq, Repr

def add : hnum → hnum → hnum
  | .r x, .r y => .r (x + y)
  | .r _, .q b => .q b
  | .q a, .r _ => .q a
  | .q a, .q b => .q (a + b + 1)

theorem add_comm (x y : hnum) : add x y = add y x := by
  cases x <;> cases y <;> simp [add] <;> omega

theorem add_assoc (x y z : hnum) : add (add x y) z = add x (add y z) := by
  cases x <;> cases y <;> cases z <;> simp [add] <;> omega

theorem zero_add (x : hnum) : add (.r 0) x = x := by cases x <;> simp [add]

theorem no_inverse (b : Nat) (y : hnum) : add (.q b) y ≠ .r 0 := by cases y <;> simp [add]

/-- the hierarchical order -/
def le : hnum → hnum → Prop
  | .r x, .r y => x ≤ y
  | .r _, .q _ => True
  | .q _, .r _ => False
  | .q a, .q b => a ≤ b

theorem add_monotone (x y z : hnum) (h : le x y) : le (add x z) (add y z) := by
  cases x <;> cases y <;> cases z <;> simp_all [le, add] <;> omega

/-- the stated products, `none` where the compendium says nothing -/
def mul : hnum → hnum → Option hnum
  | .r x, .r y => some (.r (x * y))
  | .r x, .q b => if x = 1 then some (.q b) else if x ≤ 0 then some (.r 0) else none
  | .q a, .r y => if y = 1 then some (.q a) else if y ≤ 0 then some (.r 0) else none
  | .q _, .q _ => none

def extends_mul (g : hnum → hnum → hnum) : Prop := ∀ x y z, mul x y = some z → g x y = z

/-- ((−1)(−1))·|1 = |1 but (−1)·((−1)·|1) = 0, for every completion -/
theorem no_completion_associative (g : hnum → hnum → hnum) (h : extends_mul g) :
    ¬ ∀ x y z, g (g x y) z = g x (g y z) := by
  intro ha
  have := ha (.r (-1)) (.r (-1)) (.q 0)
  rw [h _ _ _ (by decide : mul (.r (-1)) (.r (-1)) = some (.r 1)),
      h _ _ _ (by decide : mul (.r 1) (.q 0) = some (.q 0)),
      h _ _ _ (by decide : mul (.r (-1)) (.q 0) = some (.r 0)),
      h _ _ _ (by decide : mul (.r (-1)) (.r 0) = some (.r 0))] at this
  exact absurd this (by decide)

/-- (1 + (−1))·|1 = 0 but 1·|1 + (−1)·|1 = |1, for every completion -/
theorem no_completion_distributive (g : hnum → hnum → hnum) (h : extends_mul g) :
    ¬ ∀ x y z, g (add y z) x = add (g y x) (g z x) := by
  intro hd
  have := hd (.q 0) (.r 1) (.r (-1))
  rw [show add (.r 1) (.r (-1)) = .r 0 by decide] at this
  rw [h _ _ _ (by decide : mul (.r 0) (.q 0) = some (.r 0)),
      h _ _ _ (by decide : mul (.r 1) (.q 0) = some (.q 0)),
      h _ _ _ (by decide : mul (.r (-1)) (.q 0) = some (.r 0))] at this
  exact absurd this (by decide)

/-- extinction isn't division: nothing times 0 gives back |a -/
theorem extinction_not_division (g : hnum → hnum → hnum) (h : extends_mul g) (a b : Nat) :
    g (.r (-(b + 1 : Int))) (.r 0) ≠ .q a := by
  rw [h _ _ _ (rfl : mul (.r (-(b + 1 : Int))) (.r 0) = some (.r (-(b + 1 : Int) * 0)))]
  simp

end pleccative.model_h
