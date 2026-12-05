/-
  The Plane: the associative way out.

  Put + at 1, | at ω, − at ω² in the complex plane (ω = e^{2πi/3}). Adding is
  just vector addition, so it's associative, but now +1 and −1 don't cancel;
  you need all three: +1 + (−1) + |1 = 0, because 1 + ω + ω² = 0.
  (This is the same thing as Tim Golden's "polysign" P3, and it's the complex
  numbers in disguise.)

  Integer points are the Eisenstein integers a + bω. Here we check the
  compendium's factorizations, and that the Plane is exactly "piles, modulo
  three-way cancellation".
-/
import Pleccative.SignHypergroup

namespace Pleccative

/-- a + bω -/
structure Eis where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Eis

instance : Add Eis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg Eis := ⟨fun x => ⟨-x.a, -x.b⟩⟩
/-- uses ω² = −1 − ω -/
instance : Mul Eis := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩
instance : OfNat Eis n := ⟨⟨n, 0⟩⟩

def ω : Eis := ⟨0, 1⟩

def norm (x : Eis) : Int := x.a * x.a - x.a * x.b + x.b * x.b

theorem norm_mul (x y : Eis) : norm (x * y) = norm x * norm y := by
  cases x; cases y; simp only [norm, HMul.hMul, Mul.mul]; grind

example : ω * ω * ω = 1 := by decide
example : 1 + ω + ω * ω = 0 := by decide

/-! the factorizations listed in the compendium -/
example : (⟨3, 1⟩ : Eis) * (3 + ω * ω) = 7 := by decide
example : (⟨4, 1⟩ : Eis) * (4 + ω * ω) = 13 := by decide
example : (⟨5, 2⟩ : Eis) * (5 + 2 * (ω * ω)) = 19 := by decide
example : -(ω * ω) * ((1 + -ω) * (1 + -ω)) = 3 := by decide

/-- the six units of the integer Plane: ±1, ±ω, ±ω² all have norm 1 -/
example : norm 1 = 1 ∧ norm ω = 1 ∧ norm (ω * ω) = 1 ∧
    norm (-1) = 1 ∧ norm (-ω) = 1 ∧ norm (-(ω * ω)) = 1 := by decide

end Eis

/-! ### piles to the Plane -/

/-- (P, N, Q) ↦ P·1 + N·ω² + Q·ω = (P − N) + (Q − N)ω -/
def toPlane (P N Q : Int) : Eis := ⟨P - N, Q - N⟩

/-- three-way cancellation: (+t, −t, |t) is zero in the Plane -/
theorem toPlane_triple (t : Int) : toPlane t t t = 0 := by
  simp [toPlane]; rfl

/-- but two-way cancellation is not: +1 and −1 leave something behind -/
example : toPlane 1 1 0 ≠ 0 := by decide

/-- the inverse of +1 in the Plane is the pile (0, 1, 1), i.e. −1 together with |1 -/
example : toPlane 1 0 0 + toPlane 0 1 1 = 0 := by decide

theorem toPlane_add (P N Q P' N' Q' : Int) :
    toPlane (P + P') (N + N') (Q + Q') = toPlane P N Q + toPlane P' N' Q' := by
  show Eis.mk _ _ = Eis.mk (P - N + (P' - N')) (Q - N + (Q' - N'))
  congr 1 <;> omega

/-- **The Plane forgets exactly the three-way cancellations**: two piles land
    on the same point iff they differ by the same amount on every ray. -/
theorem toPlane_eq_iff (P N Q P' N' Q' : Int) :
    toPlane P N Q = toPlane P' N' Q' ↔ P - P' = N - N' ∧ N - N' = Q - Q' := by
  simp only [toPlane, Eis.mk.injEq]; omega

/-- the cyclic sign product is just multiplying the units 1, ω, ω² -/
def Sign.unit : Sign → Eis
  | .pos => 1
  | .plec => Eis.ω
  | .neg => Eis.ω * Eis.ω

theorem unit_mul (s t : Sign) : Sign.unit (s * t) = Sign.unit s * Sign.unit t := by
  cases s <;> cases t <;> decide

end Pleccative
