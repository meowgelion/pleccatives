/-
  The sign shadow.

  Forget sizes and only remember which ray a number is on (or that it's 0).
  Then "add" two signs by listing every sign the answer could have:

    0 ⊞ x = {x}        x ⊞ x = {x}        x ⊞ y = {x, y, 0}  (x ≠ y, both nonzero)

  e.g. + ⊞ − = {+, −, 0} because +a ⊙ −b can come out any of those ways.

  This little 4-element thing is *associative* as a hyperoperation, even though
  ⊙ isn't. Restricted to {0, +, −} it's the usual sign hyperfield from tropical
  geometry; we just glued three of them together at 0.

  What it can't be is a hyperfield: in a hyperfield every element has exactly one
  "negative", and here + has two (− and |). Same obstruction as always.
-/
import pleccative.symmetry

namespace pleccative

inductive ysgn where
  | z | p | n | q
  deriving DecidableEq, Repr

/-- a subset of {0, +, −, |}, as four yes/no flags -/
structure yset where
  hz : Bool
  hp : Bool
  hn : Bool
  hq : Bool
  deriving DecidableEq, Repr

namespace yset

def single : ysgn → yset
  | .z => ⟨true, false, false, false⟩
  | .p => ⟨false, true, false, false⟩
  | .n => ⟨false, false, true, false⟩
  | .q => ⟨false, false, false, true⟩

def union (A B : yset) : yset := ⟨A.hz || B.hz, A.hp || B.hp, A.hn || B.hn, A.hq || B.hq⟩

def mem (A : yset) : ysgn → Bool
  | .z => A.hz
  | .p => A.hp
  | .n => A.hn
  | .q => A.hq

def all : yset := ⟨true, true, true, true⟩
def empty : yset := ⟨false, false, false, false⟩

/-- union over the members of A of `f a` -/
def bind (A : yset) (f : ysgn → yset) : yset :=
  union (union (if A.hz then f .z else empty) (if A.hp then f .p else empty))
        (union (if A.hn then f .n else empty) (if A.hq then f .q else empty))

end yset

open yset

/-- the sign hyperaddition -/
def hadd : ysgn → ysgn → yset
  | .z, b => single b
  | a, .z => single a
  | a, b => if a = b then single a else union (union (single a) (single b)) (single .z)

/-- extend to "set ⊞ element" and "element ⊞ set" -/
def hadd_sl (A : yset) (c : ysgn) : yset := A.bind (fun a => hadd a c)
def hadd_sr (a : ysgn) (B : yset) : yset := B.bind (fun b => hadd a b)

theorem hadd_assoc (a b c : ysgn) : hadd_sl (hadd a b) c = hadd_sr a (hadd b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem hadd_comm (a b : ysgn) : hadd a b = hadd b a := by
  cases a <;> cases b <;> decide

theorem hadd_zero (a : ysgn) : hadd .z a = single a := by cases a <;> rfl

/-- reproductive: a ⊞ (everything) = everything, so it's a hypergroup in Marty's sense -/
theorem reproductive (a : ysgn) : hadd_sr a all = all := by cases a <;> decide

/-- + has two "negatives". That's why this can't be a canonical hypergroup / hyperfield. -/
theorem two_negatives : (hadd .p .n).mem .z ∧ (hadd .p .q).mem .z ∧ ysgn.n ≠ ysgn.q := by decide

/-- cyclic sign multiplication on the shadow (0 absorbs) -/
def ymul : ysgn → ysgn → ysgn
  | .z, _ => .z
  | _, .z => .z
  | .p, b => b
  | a, .p => a
  | .q, .q => .n
  | .q, .n => .p
  | .n, .q => .p
  | .n, .n => .q

/-- multiplication distributes: a·(b ⊞ c) = a·b ⊞ a·c, as sets -/
theorem ymul_distrib (a b c : ysgn) :
    (hadd b c).bind (fun x => single (ymul a x)) = hadd (ymul a b) (ymul a c) := by
  cases a <;> cases b <;> cases c <;> decide

/-! ### the arms really do cast this shadow -/

def shadow : arms → ysgn
  | .zero => .z
  | .ray .pos _ => .p
  | .ray .neg _ => .n
  | .ray .plec _ => .q

/-- whatever x ⊙ y is, its sign is one of the signs the shadow allows -/
theorem shadow_comb (x y : arms) : (hadd (shadow x) (shadow y)).mem (shadow (x ⊙ y)) = true := by
  rcases x with _ | ⟨s, a⟩ <;> rcases y with _ | ⟨t, b⟩
  · rfl
  · cases t <;> rfl
  · cases s <;> rfl
  · cases s <;> cases t <;> simp only [arms.comb] <;> (repeat' split) <;> first | rfl | decide | simp_all

end pleccative
