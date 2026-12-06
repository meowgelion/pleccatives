/-
  the bracket game with three numbers on three rays, solved.

  sizes a ≤ b ≤ c on three different rays s, t, u. up to commutativity there are
  three bracketings and here's what each one gives.
-/
import pleccative.tropical

namespace pleccative
open arms

theorem three_brackets {s t u : sign} (hst : s ≠ t) (htu : t ≠ u) (hsu : s ≠ u)
    {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (of s a ⊙ of t b) ⊙ of u c = of u (c - b + a) ∧
    (of s a ⊙ of u c) ⊙ of t b = (if a + b ≤ c then of u (c - a - b) else of t (a + b - c)) ∧
    (of t b ⊙ of u c) ⊙ of s a = (if a + b ≤ c then of u (c - a - b) else of s (a + b - c)) := by
  have hts : t ≠ s := fun e => hst e.symm
  have hut : u ≠ t := fun e => htu e.symm
  have hus : u ≠ s := fun e => hsu e.symm
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [comb_ne hst, comb_ne hsu, comb_ne htu, ite_comb, comb_ne hts, comb_ne hus,
    comb_ne hut] <;>
  (repeat' split) <;> simp_all [of_eq_of, of_eq_zero, zero_eq_of] <;> omega

/-- the example |5, 4, −4 -/
example : (plus 4 ⊙ minus 4) ⊙ plec 5 = plec 5 ∧ (plus 4 ⊙ plec 5) ⊙ minus 4 = minus 3 ∧
    (minus 4 ⊙ plec 5) ⊙ plus 4 = plus 3 := by decide

end pleccative
