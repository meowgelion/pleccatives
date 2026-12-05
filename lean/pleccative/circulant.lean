/-
  matrices: the circulant model

  let p be the 3×3 matrix that cycles the three signs, so i = +1, p = |1,
  p² = −1 and p³ = i. matrices of the form a·i + b·p + c·p² are "circulant".
  they're closed under + and ×, commute with each other, and ×-ing them is
  exactly the cyclic sign product extended to mixtures. so the three numbers
  (a, b, c) are a pile (+a, |b, −c) that you can also multiply.

  what's proved here (integer entries):
  * the coefficient-triple algebra really is 3×3 circulant matrices (`to_mat_mul`)
  * p³ = i, it's a commutative ring, and it has zero divisors (so not every
    nonzero thing can be divided by)
  * two ring maps out of it: "mass" a + b + c, and the plane a + bω + cω².
    together they lose no information (`mass_plane_inj`)
  * det = a³ + b³ + c³ − 3abc = mass × (plane norm)
  * arms multiplication goes in perfectly (`embed_mul`), arms addition can't go
    in at all (`no_additive_embedding`), so matrices are a model of piles,
    not of arms addition.
-/
import pleccative.hyperfields

namespace pleccative

/-- a·i + b·p + c·p², coefficients on +, |, − -/
structure circ where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace circ

instance : Add circ := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg circ := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
/-- cyclic convolution: p^j · p^k = p^(j+k mod 3) -/
instance : Mul circ := ⟨fun x y =>
  ⟨x.a * y.a + x.b * y.c + x.c * y.b,
   x.a * y.b + x.b * y.a + x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a⟩⟩
instance : OfNat circ n := ⟨⟨n, 0, 0⟩⟩

def i : circ := ⟨1, 0, 0⟩
def p : circ := ⟨0, 1, 0⟩

theorem mul_def (x y : circ) : x * y =
    ⟨x.a * y.a + x.b * y.c + x.c * y.b, x.a * y.b + x.b * y.a + x.c * y.c,
     x.a * y.c + x.b * y.b + x.c * y.a⟩ := rfl
theorem add_def (x y : circ) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl

example : p * p = ⟨0, 0, 1⟩ := by decide
example : p * p * p = i := by decide

theorem mul_comm (x y : circ) : x * y = y * x := by
  cases x; cases y; simp only [mul_def, mk.injEq]; grind
theorem mul_assoc (x y z : circ) : x * y * z = x * (y * z) := by
  cases x; cases y; cases z; simp only [mul_def, mk.injEq]; grind
theorem mul_add (x y z : circ) : x * (y + z) = x * y + x * z := by
  cases x; cases y; cases z; simp only [mul_def, add_def, mk.injEq]; grind
theorem one_mul (x : circ) : i * x = x := by
  cases x; simp only [mul_def, i, mk.injEq]; grind

/-- i + p + p² times i − p is 0: a zero divisor, so division can't always work -/
example : (⟨1, 1, 1⟩ : circ) * ⟨1, -1, 0⟩ = 0 := by decide

/-! ### as actual 3×3 matrices -/

def mat := Fin 3 → Fin 3 → Int

def mmul (m n : mat) : mat := fun r c => m r 0 * n 0 c + m r 1 * n 1 c + m r 2 * n 2 c

/-- the circulant matrix of a·i + b·p + c·p², where p sends basis vector k to k+1 -/
def to_mat (x : circ) : mat := fun r c =>
  match (r.val + 3 - c.val) % 3 with
  | 0 => x.a
  | 1 => x.b
  | _ => x.c

/-- **multiplying triples = multiplying the circulant matrices** -/
theorem to_mat_mul (x y : circ) : to_mat (x * y) = mmul (to_mat x) (to_mat y) := by
  funext r c
  obtain ⟨r, hr⟩ := r; obtain ⟨c, hc⟩ := c
  cases x; cases y
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hr' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
    simp [to_mat, mmul, mul_def] <;> grind

/-- the matrix p from the picture: it cycles + → | → − → + -/
example : to_mat p = fun r c => if r.val = (c.val + 1) % 3 then 1 else 0 := by
  funext r c; revert r c; decide

/-! ### the two ring maps -/

/-- total mass: plug in p = 1 -/
def mass (x : circ) : Int := x.a + x.b + x.c

/-- the plane: plug in p = ω. a + bω + cω² = (a − c) + (b − c)ω -/
def plane (x : circ) : eis := ⟨x.a - x.c, x.b - x.c⟩

theorem mass_mul (x y : circ) : mass (x * y) = mass x * mass y := by
  cases x; cases y; simp only [mass, mul_def]; grind

theorem plane_mul (x y : circ) : plane (x * y) = plane x * plane y := by
  cases x; cases y
  simp only [plane, mul_def]
  show eis.mk _ _ = eis.mk _ _
  congr 1 <;> grind

theorem plane_add (x y : circ) : plane (x + y) = plane x + plane y := by
  show eis.mk ((x.a + y.a) - (x.c + y.c)) ((x.b + y.b) - (x.c + y.c)) =
    eis.mk ((x.a - x.c) + (y.a - y.c)) ((x.b - x.c) + (y.b - y.c))
  congr 1 <;> omega

/-- mass and plane together remember everything -/
theorem mass_plane_inj (x y : circ) (h1 : mass x = mass y) (h2 : plane x = plane y) : x = y := by
  cases x; cases y
  simp only [mass, plane, eis.mk.injEq] at h1 h2
  simp only [mk.injEq]; omega

/-- the plane forgets exactly the three-way cancellation i + p + p² -/
example : plane ⟨1, 1, 1⟩ = 0 ∧ mass ⟨1, 1, 1⟩ = 3 := by decide

/-- **determinant = mass × plane norm** (the "cubic Pythagoras" identity
    a³ + b³ + c³ − 3abc factors) -/
def det (x : circ) : Int := x.a ^ 3 + x.b ^ 3 + x.c ^ 3 - 3 * x.a * x.b * x.c

theorem det_eq (x : circ) : det x = mass x * eis.norm (plane x) := by
  cases x; simp only [det, mass, plane, eis.norm]; grind

theorem det_mul (x y : circ) : det (x * y) = det x * det y := by
  rw [det_eq, det_eq, det_eq, mass_mul, plane_mul, eis.norm_mul]; grind

theorem mass_add (x y : circ) : mass (x + y) = mass x + mass y := by
  simp only [mass, add_def]; omega

/-! ### mandelbrot splits: iterate z ↦ z² + c on triples, and mass / plane just
    iterate the ordinary maps on ℤ and on the eisenstein integers -/

def iter (c : circ) : Nat → circ
  | 0 => ⟨0, 0, 0⟩
  | n + 1 => iter c n * iter c n + c

def iter_int (c : Int) : Nat → Int
  | 0 => 0
  | n + 1 => iter_int c n * iter_int c n + c

def iter_eis (c : eis) : Nat → eis
  | 0 => ⟨0, 0⟩
  | n + 1 => iter_eis c n * iter_eis c n + c

theorem mass_iter (c : circ) (n : Nat) : mass (iter c n) = iter_int (mass c) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter, iter_int, mass_add, mass_mul, ih]

theorem plane_iter (c : circ) (n : Nat) : plane (iter c n) = iter_eis (plane c) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter, iter_eis, plane_add, plane_mul, ih]

end circ

/-! ### arms inside the circulant world -/

open arms

/-- a pleccative number as a coefficient triple -/
def embed (x : arms) : circ :=
  match x.sgn with
  | .pos => ⟨x.mag, 0, 0⟩
  | .plec => ⟨0, x.mag, 0⟩
  | .neg => ⟨0, 0, x.mag⟩

/-- multiplication goes in perfectly -/
theorem embed_mul (x y : arms) : embed (arms.mul x y) = embed x * embed y := by
  rw [← of_sgn_mag x, ← of_sgn_mag y]
  generalize x.sgn = s; generalize y.sgn = t; generalize x.mag = m; generalize y.mag = n
  by_cases hm : m = 0
  · subst hm; cases t <;> simp [embed, arms.mul, circ.mul_def]
  by_cases hn : n = 0
  · subst hn; cases s <;> simp [embed, arms.mul, circ.mul_def]
  rw [code.mul_of_of s t m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)]
  cases s <;> cases t <;>
    simp [embed, sgn_of (Nat.pos_of_ne_zero hm), sgn_of (Nat.pos_of_ne_zero hn),
      sgn_of (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)), circ.mul_def] <;>
    first | rfl | grind

/-- **addition can't go in**: matrix addition is associative, so any map that
    respects arms addition (even just on ±1, |1) squashes +2 onto 0 -/
theorem no_additive_embedding (f : arms → circ)
    (hf : ∀ x y, x.mag ≤ 1 → y.mag ≤ 1 → f (x ⊙ y) = f x + f y) (h0 : f zero = 0) :
    f (plus 2) = f zero := by
  let mo : mon circ :=
    { mul := (· + ·), one := 0
      mul_assoc := by intro a b c; cases a; cases b; cases c; simp only [circ.add_def, circ.mk.injEq]; omega
      one_mul := by intro a; cases a; show circ.mk (0 + _) (0 + _) (0 + _) = _; simp
      mul_one := by intro a; cases a; show circ.mk (_ + 0) (_ + 0) (_ + 0) = _; simp }
  exact no_twos_complement mo f hf h0

end pleccative
