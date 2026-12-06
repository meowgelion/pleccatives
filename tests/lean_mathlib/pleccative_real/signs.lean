/-
  Sign-level helpers shared by the models.

  * `smul`: the cyclic sign product (+ is 1, | is w, − is w²)
  * `third`: the sign that isn't either of two different signs
  * `f4`: the 4-element field F₄ = {0} ∪ signs, where s + s = 0 and two different
    signs add to the third. It's the sign level of model K.
-/
import Mathlib
import pleccative.basic

namespace pleccative_real
open pleccative (sign)

instance : Fintype sign where
  elems := {.pos, .neg, .plec}
  complete := by intro x; cases x <;> decide

/-- the cyclic sign product -/
def smul : sign → sign → sign
  | .pos, t => t
  | s, .pos => s
  | .plec, .plec => .neg
  | .plec, .neg => .pos
  | .neg, .plec => .pos
  | .neg, .neg => .plec

/-- the inverse sign -/
def sinv : sign → sign
  | .pos => .pos
  | .plec => .neg
  | .neg => .plec

theorem smul_assoc (r s t : sign) : smul (smul r s) t = smul r (smul s t) := by
  revert r s t; decide
theorem smul_comm (s t : sign) : smul s t = smul t s := by revert s t; decide
theorem smul_pos (s : sign) : smul .pos s = s := by cases s <;> rfl
theorem smul_sinv (s : sign) : smul s (sinv s) = .pos := by cases s <;> rfl
theorem smul_inj (r : sign) {s t : sign} : smul r s = smul r t ↔ s = t := by
  revert r s t; decide

def third : sign → sign → sign
  | .pos, .neg => .plec | .neg, .pos => .plec
  | .pos, .plec => .neg | .plec, .pos => .neg
  | _, _ => .pos

theorem third_comm (s t : sign) : third s t = third t s := by revert s t; decide
theorem third_ne_left {s t : sign} (h : s ≠ t) : third s t ≠ s := by revert s t; decide
theorem third_ne_right {s t : sign} (h : s ≠ t) : third s t ≠ t := by revert s t; decide
theorem third_third {s t : sign} (h : s ≠ t) : third (third s t) t = s := by revert s t; decide
theorem third_third_left {s t : sign} (h : s ≠ t) : third (third s t) s = t := by revert s t; decide
theorem smul_third (r : sign) {s t : sign} (h : s ≠ t) :
    smul r (third s t) = third (smul r s) (smul r t) := by revert r s t; decide

/-- F₄: zero or a sign -/
inductive f4 where
  | o : f4
  | e : sign → f4
  deriving DecidableEq

instance : Fintype f4 where
  elems := {.o, .e .pos, .e .neg, .e .plec}
  complete := by intro x; rcases x with _ | s <;> (try cases s) <;> decide

namespace f4

def add : f4 → f4 → f4
  | o, x => x
  | x, o => x
  | e s, e t => if s = t then o else e (third s t)

def mul : f4 → f4 → f4
  | o, _ => o
  | _, o => o
  | e s, e t => e (smul s t)

theorem add_comm (x y : f4) : add x y = add y x := by revert x y; decide
theorem add_assoc (x y z : f4) : add (add x y) z = add x (add y z) := by revert x y z; decide
theorem rot3 (a b c : f4) : add a (add b c) = add b (add c a) := by revert a b c; decide
theorem add_o (x : f4) : add x o = x := by cases x <;> rfl
@[simp] theorem o_add (x : f4) : add o x = x := by cases x <;> rfl

/-- rotating every sign by r is an automorphism of F₄ -/
def rot (r : sign) : f4 → f4
  | o => o
  | e s => e (smul r s)

theorem rot_add (r : sign) (x y : f4) : rot r (add x y) = add (rot r x) (rot r y) := by
  revert r x y; decide

end f4

end pleccative_real
