/-
  Where pleccatives sit next to hyperfields and tracts.

  * Forget the sign and keep the size: you land in Viro's triangle hyperfield.
    |x + y| is always a valid third side of a triangle with sides |x|, |y|.
  * The associator defect: how far apart the two bracketings land, measured
    along the tripod, is 2·min(a, b, c, a + c − b). (Compare Kim's
    three-sign hypernumbers, where the defect is 2·min(a, b).)
  * Baker–Bowler tracts need a unique ε with 1 + ε "null". Pleccatives have two
    (−1 and |1), and the cyclic sign group has no ε with ε² = 1 except 1. The
    "null set" (piles that can vanish = triangles) is otherwise as nice as it
    gets: closed under adding piles and under the sign/scale action.
-/
import pleccative.bits

set_option linter.unusedSimpArgs false

namespace pleccative
open arms

/-! ### sizes live in the triangle hyperfield -/

/-- `c ∈ a ⊞ b` in Viro's triangle hyperfield (integer version) -/
def tri_sum (a b c : Nat) : Prop := a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

theorem size_in_triangle (x y : arms) : tri_sum x.mag y.mag (x ⊙ y).mag := by
  rw [← of_sgn_mag x, ← of_sgn_mag y, comb_of]
  simp only [mag_of]
  unfold tri_sum
  (repeat' split) <;> simp only [mag_of] <;> omega

/-- and sizes multiply exactly (for the cyclic product) -/
theorem size_mul (x y : arms) : (arms.mul x y).mag = x.mag * y.mag := by
  simp [arms.mul]

/-! ### the associator defect -/

theorem tdist_of (s t : sign) (m n : Nat) :
    tdist (of s m) (of t n) =
      if s = t ∨ m = 0 ∨ n = 0 then (m - n) + (n - m) else m + n := by
  unfold tdist
  by_cases hm : m = 0
  · subst hm; simp
  · by_cases hn : n = 0
    · subst hn; simp
    · rw [sgn_of (by omega : 0 < m), sgn_of (by omega : 0 < n)]
      simp [hm, hn]

theorem tdist_ite_left (p : Prop) [Decidable p] (a b c : arms) :
    tdist (if p then a else b) c = if p then tdist a c else tdist b c := by split <;> rfl
theorem tdist_ite_right (p : Prop) [Decidable p] (a b c : arms) :
    tdist c (if p then a else b) = if p then tdist c a else tdist c b := by split <;> rfl

/-- **Associator defect.** For +a, −b, |c the two bracketings land
    2·min(a, b, c, a + c − b) apart along the tripod. (Any other assignment of
    the three rays is a relabelling, so it's the same formula with y in the middle.) -/
theorem comb_ne {s t : sign} (h : s ≠ t) (m n : Nat) :
    of s m ⊙ of t n = if n ≤ m then of s (m - n) else of t (n - m) := by
  rw [comb_of]; simp [h]

set_option maxHeartbeats 4000000 in
theorem associator_defect (a b c : Nat) :
    tdist ((plus a ⊙ minus b) ⊙ plec c) (plus a ⊙ (minus b ⊙ plec c)) =
      2 * min (min a b) (min c (a + c - b)) := by
  simp only [plus, minus, plec]
  rw [comb_ne (by decide) a b, comb_ne (by decide) b c]
  by_cases h1 : b ≤ a <;> by_cases h2 : c ≤ b <;> simp only [h1, h2, if_true, if_false] <;>
    rw [comb_ne (by decide), comb_ne (by decide)] <;>
    simp only [tdist_ite_left, tdist_ite_right, tdist_of, reduceCtorEq, false_or, if_false,
      if_true, true_or, or_true] <;>
    (repeat' split) <;> omega

example : tdist ((plus 1 ⊙ minus 1) ⊙ plec 1) (plus 1 ⊙ (minus 1 ⊙ plec 1)) = 2 := by decide

/-! ### tracts -/

/-- a pile is "null" if it can vanish completely -/
def null (p : pile) : Prop := in_hyper p zero

/-- null piles add up to null piles -/
theorem null_add {p q : pile} (hp : null p) (hq : null q) : null (p + q) := by
  have := hyper_comb hp hq
  simpa using this

/-- rotating the rays keeps a pile null -/
theorem null_rotate {p : pile} (hp : null p) : null ⟨p.neg, p.plec, p.pos⟩ := by
  obtain ⟨u, v, w, h1, h2, h3⟩ := hp
  simp only [raw] at h1 h2 h3
  exact ⟨w, u, v, by simp only [raw]; omega, by simp only [raw]; omega, by simp only [raw]; omega⟩

/-- scaling keeps a pile null -/
theorem null_scale {p : pile} (k : Nat) (hp : null p) : null ⟨k * p.pos, k * p.neg, k * p.plec⟩ := by
  obtain ⟨u, v, w, h1, h2, h3⟩ := hp
  simp [raw] at h1 h2 h3
  refine ⟨k * u, k * v, k * w, ?_, ?_, ?_⟩ <;> simp [raw, h1, h2, h3, Nat.mul_add]

/-- **Tract axiom (T2) fails**: +1 is cancelled by two different things. -/
theorem two_epsilons : null ⟨1, 1, 0⟩ ∧ null ⟨1, 0, 1⟩ :=
  ⟨⟨1, 0, 0, rfl, rfl, rfl⟩, ⟨0, 1, 0, rfl, rfl, rfl⟩⟩

/-- and in the cyclic sign group nothing but + squares to + (a tract's ε must) -/
theorem no_square_root_of_one (e : sign) (h : e * e = .pos) : e = .pos := by
  cases e <;> first | rfl | exact absurd h (by decide)

end pleccative
