/-
  comparing with kim's three-sign cancellation hypernumbers (arXiv:2602.21207).

  there the third sign Λ doesn't fight: Λa ⊞ ±b = Λ(a + b). only Λ ⊞ Λ is
  multivalued. we model the single-valued part (our | standing in for Λ) and
  check the paper's associator numbers: for +a, −b, Λc the two bracketings give
  Λ(c + |a − b|) and Λ(a + b + c), a gap of 2·min(a, b).
  (in the arms the gap is 2·min(a, b, c, a + c − b), see hyperfields.lean)
-/
import pleccative.bracket_game

namespace pleccative
open arms

/-- kim's addition when at most one side is Λ -/
def kim_add (x y : arms) : arms :=
  if x.mag = 0 then y else if y.mag = 0 then x
  else if x.sgn = .plec ∨ y.sgn = .plec then of .plec (x.mag + y.mag)
  else x ⊙ y

theorem kim_brackets (a b c : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    kim_add (kim_add (plus a) (minus b)) (plec c) = plec (c + ((a - b) + (b - a))) ∧
    kim_add (plus a) (kim_add (minus b) (plec c)) = plec (a + b + c) := by
  simp only [plus, minus, plec]
  have h1 : kim_add (of .pos a) (of .neg b) = of .pos a ⊙ of .neg b := by
    simp [kim_add, sgn_of ha, sgn_of hb, Nat.ne_of_gt ha, Nat.ne_of_gt hb]
  have hm : (of .pos a ⊙ of .neg b).mag = (a - b) + (b - a) := by
    rw [comb_ne (by decide)]; split <;> simp <;> omega
  have hs : (of .pos a ⊙ of .neg b).sgn ≠ .plec := by
    rw [comb_ne (by decide)]
    split
    · by_cases h : a - b = 0
      · simp [h]
      · rw [sgn_of (by omega)]; decide
    · rw [sgn_of (by omega)]; decide
  constructor
  · rw [h1]
    unfold kim_add
    by_cases h0 : (of .pos a ⊙ of .neg b).mag = 0
    · rw [if_pos h0]; rw [hm] at h0; congr 1; omega
    · rw [if_neg h0, if_neg (by simp; omega), if_pos (Or.inr (sgn_of hc)), hm, mag_of]
      congr 1; omega
  · have h2 : kim_add (of .neg b) (of .plec c) = of .plec (b + c) := by
      simp [kim_add, sgn_of hb, sgn_of hc, Nat.ne_of_gt hb, Nat.ne_of_gt hc]
    rw [h2]
    simp [kim_add, sgn_of ha, sgn_of (by omega : 0 < b + c), Nat.ne_of_gt ha]
    rw [if_neg (by omega)]; congr 1; omega

end pleccative
