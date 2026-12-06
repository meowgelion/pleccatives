/-
  compendium model O: real pleccation x|b (an operation on ordinary numbers, b > 0)
    |x| > b : x − sgn(x)·b      |x| = b : 0      0 < |x| < b : x + sgn(x)·b      x = 0 : {−b, +b}

  verdict: well defined; all seven worked examples confirmed; nonzero outputs
  keep the sign of x (proved). it is genuinely set-valued at 0, so repeating it
  needs a convention (none given). note that two pleccations do NOT commute in
  general (x|a)|b ≠ (x|b)|a, e.g. x = 36, a = 19, b = 18.
-/
import pleccative.bit_widths

namespace pleccative.model_o

def sgnI (x : Int) : Int := if x > 0 then 1 else if x < 0 then -1 else 0
def absI (x : Int) : Int := if x < 0 then -x else x

/-- the set of results, as a list -/
def pl (x b : Int) : List Int :=
  if x = 0 then [-b, b]
  else if absI x > b then [x - sgnI x * b]
  else if absI x = b then [0]
  else [x + sgnI x * b]

theorem examples :
    pl 5 3 = [2] ∧ pl 3 5 = [8] ∧ pl 5 5 = [0] ∧ pl (-5) 3 = [-2] ∧ pl (-3) 5 = [-8] ∧
    pl 0 5 = [-5, 5] ∧ pl (5 - 4) 2 = [3] := by decide

/-- nonzero outputs keep the sign of x -/
theorem keeps_sign (x b : Int) (hb : 0 < b) (hx : x ≠ 0) (y : Int) (hy : y ∈ pl x b) (hy0 : y ≠ 0) :
    (0 < x ↔ 0 < y) := by
  simp only [pl, hx, if_false, absI, sgnI] at hy
  (repeat' split at hy) <;> simp_all <;> omega

/-- pleccations don't commute -/
example : (pl 36 19).flatMap (pl · 18) ≠ (pl 36 18).flatMap (pl · 19) := by decide

end pleccative.model_o
