/-
  compendium model V: six signs from laurent series

  a nonzero real laurent series f = a·t^k + … gets the sign sgn(a)·ω^k, a sixth
  root of unity. multiplying series multiplies signs; adding can cancel leading
  terms. the induced "sign arithmetic" (krasner's quotient) on {0} ∪ six signs is:
    s ⊞ 0 = {s},  s ⊞ s = {s},  s ⊞ (−s) = everything,  s ⊞ t = {s, t} otherwise
  (equal leading exponents mod 3 with opposite sign can cancel; otherwise the
  lower exponent wins.)

  verdict: consistent; it's a genuine hyperfield (checked below on all 7 elements),
  because it's a quotient of a field. it has six signs, an even number, so it
  contains an honest −1: the three pleccative directions ω^j each get their own
  negative. that's exactly how it escapes the three-sign no-go. the compendium's
  "sign-group realization theorem" isn't stated precisely, so it can't be checked.
-/
import pleccative.models.model_k

namespace pleccative.model_v

/-- 0, or a sign (negative?, j) meaning ±ω^j -/
inductive v6 where
  | z : v6
  | s : Bool → Fin 3 → v6
  deriving DecidableEq, Repr

def all7 : List v6 := .z :: [false, true].flatMap (fun n => [0, 1, 2].map (fun j => .s n j))

def neg : v6 → v6
  | .z => .z
  | .s n j => .s (!n) j

def vmem (w x y : v6) : Bool :=
  match x, y with
  | .z, _ => w == y
  | _, .z => w == x
  | .s n j, .s m k =>
    if j == k then (if n == m then w == x else true) else (w == x || w == y)

def vmul : v6 → v6 → v6
  | .z, _ => .z
  | _, .z => .z
  | .s n j, .s m k => .s (xor n m) (j + k)

def lhs (w x y u : v6) : Bool := all7.any (fun v => vmem v x y && vmem w v u)
def rhs (w x y u : v6) : Bool := all7.any (fun v => vmem v y u && vmem w x v)

theorem associative :
    all7.all (fun x => all7.all (fun y => all7.all (fun u => all7.all (fun w => lhs w x y u == rhs w x y u)))) = true := by
  decide

theorem unique_negative :
    all7.all (fun x => all7.all (fun y => vmem .z x y == (y == neg x))) = true := by decide

theorem reversible :
    all7.all (fun x => all7.all (fun y => all7.all (fun u => vmem u x y == vmem y u (neg x)))) = true := by decide

theorem distributive :
    all7.all (fun a => all7.all (fun x => all7.all (fun y => all7.all (fun w =>
      a == .z || vmem (vmul a w) (vmul a x) (vmul a y) == vmem w x y)))) = true := by decide

/-- −1 = (negative, ω⁰) squares to 1, and it's not 1: six signs can hold a minus -/
example : vmul (.s true 0) (.s true 0) = .s false 0 ∧ (.s true 0 : v6) ≠ .s false 0 := by decide

end pleccative.model_v
