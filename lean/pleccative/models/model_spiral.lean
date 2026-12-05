/-
  the spiral model, defined

  the compendium only describes a picture: the pleccative branch winds around 0,
  crossing the real axis again and again. here's a concrete version and what's
  forced along the way.

  * obstruction (`spiral_obstruction`): if pleccatives sit in the complex plane and
    multiply like complex numbers with |1 acting as 1 among them (|a × |b = |(ab),
    the convention of models S and H), then |1 IS the ordinary 1. so a spiral where
    |1 ≠ 1 has to use the cyclic convention instead (|1 × |1 = −1).
  * the model: put s·a at ω^j · a^(1 + ik) (j = 0, 1, 2 for +, |, −). that's the
    plane's three rays, each twisted into a logarithmic spiral by a ↦ a^(ik).
    the twist z ↦ z·|z|^(ik) is multiplicative and one-to-one on ℂ \ {0}, so the
    cyclic product is exactly complex multiplication (checked numerically in
    python/check_spiral.py).
  * with k = 2π/ln 2 each spiral makes one full turn per doubling of the size, and
    everything can be tracked exactly on a grid: a number with size 2^(u/6) on
    sign j sits at angle (2j + u)/6 of a turn. below: angles add under ×, so
    "where you cross the real axis" is compatible with multiplication, and no two
    different pleccative numbers ever land on the same point.
  * addition isn't closed (two spiral points rarely sum to a spiral point), so it
    needs a choice: snap to the nearest point (not associative, see python), or
    make sums sets. that part stays a design choice.
-/
import pleccative.models.model_fixes

namespace pleccative.model_spiral

/-- in any monoid: an invertible idempotent is the identity -/
theorem spiral_obstruction {α : Type} (mo : mon α) (p q : α)
    (hq : mo.mul q p = mo.one) (hpp : mo.mul p p = p) : p = mo.one := by
  calc p = mo.mul mo.one p := (mo.one_mul p).symm
    _ = mo.mul (mo.mul q p) p := by rw [hq]
    _ = mo.mul q (mo.mul p p) := mo.mul_assoc q p p
    _ = mo.mul q p := by rw [hpp]
    _ = mo.one := hq

/-- a point on the sixth-grid: sign j (0 = +, 1 = |, 2 = −) and size 2^(u/6) -/
structure gpt where
  j : Fin 3
  u : Int
  deriving DecidableEq, Repr

/-- angle in sixths of a turn -/
def angle (x : gpt) : Int := (2 * (x.j.val : Int) + x.u) % 6

/-- cyclic product: signs add mod 3, sizes multiply (log sizes add) -/
def gmul (x y : gpt) : gpt := ⟨x.j + y.j, x.u + y.u⟩

theorem angle_mul (x y : gpt) : angle (gmul x y) = (angle x + angle y) % 6 := by
  cases x with | mk j u => cases y with | mk j' u' =>
  simp only [angle, gmul, Fin.val_add]
  have hj := j.isLt; have hj' := j'.isLt
  omega

/-- on the positive real axis: angle 0; on the negative real axis: angle 3 -/
def on_pos_axis (x : gpt) : Prop := angle x = 0
def on_neg_axis (x : gpt) : Prop := angle x = 3

/-- crossings are compatible with multiplication: real × real is real, with the
    usual sign rule (+·+ = +, −·− = +, +·− = −) -/
theorem crossings_multiply (x y : gpt) :
    (on_pos_axis x → on_pos_axis y → on_pos_axis (gmul x y)) ∧
    (on_neg_axis x → on_neg_axis y → on_pos_axis (gmul x y)) ∧
    (on_pos_axis x → on_neg_axis y → on_neg_axis (gmul x y)) := by
  simp only [on_pos_axis, on_neg_axis, angle_mul]
  refine ⟨fun h1 h2 => by omega, fun h1 h2 => by omega, fun h1 h2 => by omega⟩

/-- where each sign crosses the positive axis: + at sizes 2^n, | at 2^(n+2/3), − at 2^(n+1/3) -/
example : on_pos_axis ⟨0, 6⟩ ∧ on_pos_axis ⟨1, 4⟩ ∧ on_pos_axis ⟨2, 2⟩ ∧
    on_neg_axis ⟨0, 3⟩ ∧ on_neg_axis ⟨1, 1⟩ ∧ on_neg_axis ⟨2, 5⟩ := by
  unfold on_pos_axis on_neg_axis; decide

/-- different pleccative numbers never coincide: same size and same angle means same sign -/
theorem no_collisions (x y : gpt) (hu : x.u = y.u) (ha : angle x = angle y) : x = y := by
  cases x with | mk j u => cases y with | mk j' u' =>
  simp only [angle] at ha hu
  subst hu
  have hj := j.isLt; have hj' := j'.isLt
  have : j.val = j'.val := by omega
  simp [Fin.ext this]

/-- with no twist (k = 0) it's just the plane's three rays: the sign alone sets the angle -/
def angle0 (x : gpt) : Int := (2 * (x.j.val : Int)) % 6
example : angle0 ⟨1, 7⟩ = angle0 ⟨1, 0⟩ := by decide

end pleccative.model_spiral
