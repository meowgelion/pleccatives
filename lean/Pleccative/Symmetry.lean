/-
  Symmetries and multiplication.

  * Shuffling the three rays any way you like never changes how ⊙ behaves.
    (⊙ has all six symmetries of the three signs. Nothing is special about +.)
  * Stretching every size by the same factor k also respects ⊙.
  * Cyclic multiplication is "rotate the ray, then stretch", so it distributes
    over ⊙. You get distributivity for free even though ⊙ isn't associative.
  * The absorbing multiplication (| eats everything) does not distribute.
-/
import Pleccative.Hyper

set_option linter.unusedSimpArgs false

namespace Pleccative

/-- cyclic sign product: + is 0, | is 1, − is 2 in ℤ/3 -/
def Sign.mul : Sign → Sign → Sign
  | .pos, s => s
  | s, .pos => s
  | .plec, .plec => .neg
  | .plec, .neg => .pos
  | .neg, .plec => .pos
  | .neg, .neg => .plec

instance : Mul Sign := ⟨Sign.mul⟩

theorem Sign.mul_assoc (a b c : Sign) : a * b * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem Sign.mul_comm (a b : Sign) : a * b = b * a := by
  cases a <;> cases b <;> rfl
theorem Sign.mul_left_cancel {a b c : Sign} (h : a * b = a * c) : b = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact absurd h (by decide)

-- the table from the compendium: (−)(−) = |, (|)(|) = −, (−)(|) = +
example : Sign.neg * .neg = .plec ∧ Sign.plec * .plec = .neg ∧ Sign.neg * .plec = .pos := by
  decide

namespace Arms

/-! ### relabelling rays -/

def map (σ : Sign → Sign) (x : Arms) : Arms := of (σ x.sgn) x.mag

theorem map_of (σ : Sign → Sign) (s : Sign) (m : Nat) : map σ (of s m) = of (σ s) m := by
  cases m with
  | zero => rfl
  | succ k => rfl

/-- any one-to-one relabelling of the rays is an automorphism of ⊙ -/
theorem map_comb (σ : Sign → Sign) (hσ : ∀ a b, σ a = σ b → a = b) (x y : Arms) :
    map σ (x ⊙ y) = map σ x ⊙ map σ y := by
  rw [← of_sgn_mag x, ← of_sgn_mag y, map_of, map_of, comb_of, comb_of]
  generalize x.sgn = s; generalize y.sgn = t
  by_cases h : s = t
  · subst h; simp [map_of]
  · have h' : σ s ≠ σ t := fun e => h (hσ _ _ e)
    simp only [h, h', if_false]
    split <;> simp [map_of]

/-! ### stretching -/

def scale (k : Nat) (x : Arms) : Arms := of x.sgn (k * x.mag)

theorem scale_of (k : Nat) (s : Sign) (m : Nat) : scale k (of s m) = of s (k * m) := by
  cases m with
  | zero => simp [scale, mag]
  | succ j => rfl

theorem scale_comb (k : Nat) (x y : Arms) : scale k (x ⊙ y) = scale k x ⊙ scale k y := by
  rw [← of_sgn_mag x, ← of_sgn_mag y, comb_of, scale_of, scale_of, comb_of]
  generalize x.sgn = s; generalize y.sgn = t
  generalize x.mag = m; generalize y.mag = n
  cases k with
  | zero => simp only [Nat.zero_mul]; (repeat' split) <;> simp [scale_of]
  | succ k =>
    have hk : 0 < k + 1 := by omega
    by_cases h : s = t
    · subst h; simp [scale_of, Nat.mul_add]
    · simp only [h, if_false, Nat.mul_le_mul_left_iff hk]
      split <;> simp [scale_of, Nat.mul_sub]

/-! ### cyclic multiplication -/

def mul (x y : Arms) : Arms := of (x.sgn * y.sgn) (x.mag * y.mag)

theorem mul_of_left (s : Sign) (k : Nat) (y : Arms) :
    mul (of s k) y = map (fun t => s * t) (scale k y) := by
  cases k with
  | zero => simp [mul, map, scale, mag]
  | succ j =>
    simp only [mul, map, scale, mag_of, sgn_of (Nat.succ_pos j)]
    cases hy : y.mag with
    | zero => simp
    | succ n => rw [sgn_of (Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos n))]

/-- **cyclic multiplication distributes over ⊙** -/
theorem mul_comb (x y z : Arms) : mul x (y ⊙ z) = mul x y ⊙ mul x z := by
  rw [← of_sgn_mag x, mul_of_left, mul_of_left, mul_of_left, scale_comb, map_comb]
  intro a b h; exact Sign.mul_left_cancel h

theorem mul_comm (x y : Arms) : mul x y = mul y x := by
  simp [mul, Sign.mul_comm, Nat.mul_comm]

-- examples from the compendium
example : mul (N 3) (N 4) = Q 12 := rfl
example : mul (Q 3) (Q 4) = N 12 := rfl
example : mul (N 3) (Q 4) = P 12 := rfl

/-! ### the absorbing product fails to distribute -/

/-- | swallows: anything times a pleccative is pleccative -/
def Sign.absorb : Sign → Sign → Sign
  | .plec, _ => .plec
  | _, .plec => .plec
  | .pos, s => s
  | .neg, .pos => .neg
  | .neg, .neg => .pos

def amul (x y : Arms) : Arms := of (Sign.absorb x.sgn y.sgn) (x.mag * y.mag)

/-- |1 · (+1 ⊙ −1) = 0 but (|1 · +1) ⊙ (|1 · −1) = |2 -/
theorem absorbing_not_distrib : amul (Q 1) (P 1 ⊙ N 1) ≠ amul (Q 1) (P 1) ⊙ amul (Q 1) (N 1) := by
  decide

end Arms
end Pleccative
