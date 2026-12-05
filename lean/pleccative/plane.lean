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
import pleccative.sign_hypergroup

namespace pleccative

/-- a + bω -/
structure eis where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace eis

instance : Add eis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg eis := ⟨fun x => ⟨-x.a, -x.b⟩⟩
/-- uses ω² = −1 − ω -/
instance : Mul eis := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩
instance : OfNat eis n := ⟨⟨n, 0⟩⟩

def ω : eis := ⟨0, 1⟩

def norm (x : eis) : Int := x.a * x.a - x.a * x.b + x.b * x.b

theorem norm_mul (x y : eis) : norm (x * y) = norm x * norm y := by
  cases x; cases y; simp only [norm, HMul.hMul, Mul.mul]; grind

example : ω * ω * ω = 1 := by decide
example : 1 + ω + ω * ω = 0 := by decide

/-! the factorizations listed in the compendium -/
example : (⟨3, 1⟩ : eis) * (3 + ω * ω) = 7 := by decide
example : (⟨4, 1⟩ : eis) * (4 + ω * ω) = 13 := by decide
example : (⟨5, 2⟩ : eis) * (5 + 2 * (ω * ω)) = 19 := by decide
example : -(ω * ω) * ((1 + -ω) * (1 + -ω)) = 3 := by decide

/-- the six units of the integer Plane: ±1, ±ω, ±ω² all have norm 1 -/
example : norm 1 = 1 ∧ norm ω = 1 ∧ norm (ω * ω) = 1 ∧
    norm (-1) = 1 ∧ norm (-ω) = 1 ∧ norm (-(ω * ω)) = 1 := by decide

end eis

/-! ### piles to the Plane -/

/-- a pile (a, b, c) on (+, −, |) ↦ a·1 + b·ω² + c·ω = (a − b) + (c − b)ω -/
def to_plane (a b c : Int) : eis := ⟨a - b, c - b⟩

/-- three-way cancellation: (+t, −t, |t) is zero in the Plane -/
theorem to_plane_triple (t : Int) : to_plane t t t = 0 := by
  simp [to_plane]; rfl

/-- but two-way cancellation is not: +1 and −1 leave something behind -/
example : to_plane 1 1 0 ≠ 0 := by decide

/-- the inverse of +1 in the Plane is the pile (0, 1, 1), i.e. −1 together with |1 -/
example : to_plane 1 0 0 + to_plane 0 1 1 = 0 := by decide

theorem to_plane_add (a b c a' b' c' : Int) :
    to_plane (a + a') (b + b') (c + c') = to_plane a b c + to_plane a' b' c' := by
  show eis.mk _ _ = eis.mk (a - b + (a' - b')) (c - b + (c' - b'))
  congr 1 <;> omega

/-- **The Plane forgets exactly the three-way cancellations**: two piles land
    on the same point iff they differ by the same amount on every ray. -/
theorem to_plane_eq_iff (a b c a' b' c' : Int) :
    to_plane a b c = to_plane a' b' c' ↔ a - a' = b - b' ∧ b - b' = c - c' := by
  simp only [to_plane, eis.mk.injEq]; omega

/-- the cyclic sign product is just multiplying the units 1, ω, ω² -/
def sign.unit : sign → eis
  | .pos => 1
  | .plec => eis.ω
  | .neg => eis.ω * eis.ω

theorem unit_mul (s t : sign) : sign.unit (s * t) = sign.unit s * sign.unit t := by
  cases s <;> cases t <;> decide

end pleccative
