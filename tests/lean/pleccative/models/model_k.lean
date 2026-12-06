/-
  compendium model K: the tripod hyperfield (from "morgan and claude v4")

    unequal sizes: the bigger one wins
    equal sizes, different rays: the THIRD ray at that size
    equal sizes, same ray: 0 or anything strictly smaller, on any ray
  with the cyclic product.

  verdict: consistent, and it really is a hyperfield. its sign level is the
  4-element field F₄ (1 + ω = ω², x + x = 0), so K is the tropical extension of F₄:
  every element is its own negative. that's the "minus = plus" way around the
  three-sign no-go (compare `minus_collapses`). checked by the kernel for every
  triple with sizes ≤ 2 (the proof for every real size is in
  tests/lean_mathlib/pleccative_real/model_k.lean): associative, reversible, unique negative, and the sign
  rotations (unit multiplications) are automorphisms. over the reals scaling by
  any positive size is too; over the integers "anything smaller" isn't closed
  under scaling, which is the only reason we test units here.
-/
import pleccative.models.model_d

namespace pleccative.model_k
open arms

def third : sign → sign → sign
  | .pos, .neg => .plec | .neg, .pos => .plec
  | .pos, .plec => .neg | .plec, .pos => .neg
  | _, _ => .pos

/-- w ∈ x ⊞ y -/
def kmem (w x y : arms) : Bool :=
  if y.mag < x.mag then w = x
  else if x.mag < y.mag then w = y
  else if x.mag = 0 then w = zero
  else if x.sgn = y.sgn then decide (w.mag < x.mag)
  else w = of (third x.sgn y.sgn) x.mag

def els : List arms := upto 2
def lhs (w x y z : arms) : Bool := els.any (fun v => kmem v x y && kmem w v z)
def rhs (w x y z : arms) : Bool := els.any (fun v => kmem v y z && kmem w x v)

theorem associative_upto2 :
    els.all (fun x => els.all (fun y => els.all (fun z => els.all (fun w => lhs w x y z == rhs w x y z)))) = true := by
  decide

/-- each element is its own (and only) negative -/
theorem unique_negative :
    els.all (fun x => els.all (fun y => kmem zero x y == (x == y))) = true := by decide

/-- reversibility: z ∈ x ⊞ y ⟺ y ∈ x ⊞ z (with −y = y) -/
theorem reversible :
    els.all (fun x => els.all (fun y => els.all (fun z => kmem z x y == kmem y x z))) = true := by decide

/-- multiplying by |1 (rotating the rays) is an automorphism -/
def rot (x : arms) : arms := arms.mul (plec 1) x
theorem rotation_automorphism :
    els.all (fun x => els.all (fun y => els.all (fun w => kmem (rot w) (rot x) (rot y) == kmem w x y))) = true := by
  decide

/-- the sign level is F₄: distinct nonzero signs add to the third -/
example : third .pos .plec = .neg ∧ third .plec .neg = .pos ∧ third .neg .pos = .plec := by decide

end pleccative.model_k
