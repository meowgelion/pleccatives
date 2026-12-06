/-
  compendium model D: charged fusion

  positions carry a "charge" (a sign) remembering some history.
  the compendium's worked example: +5, −4, |10 ↦ |6 with charge −.

  verdict:
  * the reported |6 is impossible under ANY pleccative cancellation: the pile
    (+5, −4, |10) can only become |1, |3, |5, |7, |9 (odd sizes, by parity).
    so no bracketing, ordering or splitting gives |6 (`six_impossible`).
  * the compendium's own candidate repair (position by ordinary ⊙, charge kept
    if the new position is on the incoming sign's ray, else set to the incoming
    sign) is a well-defined state machine and gives |9 with charge − (confirmed).
  * it inherits non-associativity: the same three numbers in a different order
    end somewhere else, and the charge can't recover what was cancelled: two
    inputs with different totals end in the same (position, charge).
-/
import pleccative.models.model_h

namespace pleccative.model_d
open arms

theorem six_impossible : ¬ in_hyper ⟨5, 4, 10⟩ (plec 6) := by
  rw [show plec 6 = of .plec 6 from rfl, hyper_plec_iff]; simp [tri]

theorem nine_possible : in_hyper ⟨5, 4, 10⟩ (plec 9) := ⟨4, 1, 0, rfl, rfl, rfl⟩

structure state where
  pos : arms
  charge : sign
  deriving DecidableEq, Repr

/-- the repair rule -/
def step (st : state) (x : arms) : state :=
  let p := st.pos ⊙ x
  ⟨p, if p.sgn = x.sgn then st.charge else x.sgn⟩

/-- start from the first number, charged with its own sign -/
def run : List arms → Option state
  | [] => none
  | x :: xs => some (xs.foldl step ⟨x, x.sgn⟩)

theorem example_repair : run [plus 5, minus 4, plec 10] = some ⟨plec 9, .neg⟩ := by decide

/-- order matters -/
example : run [plus 5, plec 10, minus 4] = some ⟨plec 1, .neg⟩ := by decide

/-- charge doesn't remember enough: different piles, same final state -/
example : run [plus 2, minus 1] = run [plus 3, minus 2] ∧
    (⟨2, 1, 0⟩ : pile) ≠ ⟨3, 2, 0⟩ := by decide

end pleccative.model_d
