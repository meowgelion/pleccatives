/-
  compendium model I: the indeterminate pole

  a fourth label i. stipulated: combining +r, −r, |r all at once gives i·r (in any
  order), while +r ⊙ −r = 0 is kept; i·r cancels an ordinary pole of the same
  size; i absorbs signs under multiplication (i·r × s1 = i·r).

  verdict:
  * the three-at-once rule can't come from bracketing (the compendium says so too:
    brackets give |r or +r).
  * it also can't be "order-free AND blind to three-way cancellation": any rule on
    piles that ignores adding (+t, −t, |t) and sends the empty pile to 0 sends
    (+r, −r, |r) to 0, never to i·r (`no_invariant_i_rule`). compare
    `balance_unique`: model I has to give up the property that pins down Balance.
  * an absorbing i can't distribute: i·(+1 + (−1)) = 0 but i·(+1) + i·(−1) = i2.
    (the same row-injectivity reason as `ldist_rows_inj`.)
  otherwise consistent: binary rules for four poles are just the 4-ray arms.
-/
import pleccative.models.model_v

namespace pleccative.model_i
open arms

inductive four where
  | a : arms → four       -- an ordinary pleccative number
  | i : Nat → four        -- i·r
  deriving DecidableEq, Repr

theorem no_invariant_i_rule (f : pile → four)
    (h3 : ∀ x y z t : Nat, f ⟨x + t, y + t, z + t⟩ = f ⟨x, y, z⟩)
    (h0 : f ⟨0, 0, 0⟩ = .a zero) (r : Nat) :
    f ⟨r, r, r⟩ ≠ .i r := by
  have := h3 0 0 0 r
  simp only [Nat.zero_add] at this
  rw [this, h0]; simp

/-- four poles: (label 0..3, size). label 3 is i. -/
structure p4 where
  l : Fin 4
  n : Nat
  deriving DecidableEq, Repr

def norm4 (x : p4) : p4 := if x.n = 0 then ⟨0, 0⟩ else x
def comb4 (x y : p4) : p4 :=
  if x.n = 0 then norm4 y else if y.n = 0 then norm4 x
  else if x.l = y.l then ⟨x.l, x.n + y.n⟩
  else if y.n < x.n then ⟨x.l, x.n - y.n⟩
  else if x.n < y.n then ⟨y.l, y.n - x.n⟩ else ⟨0, 0⟩

/-- i absorbs: i·r × (anything) = i·(r·size) -/
def imul (x y : p4) : p4 :=
  if x.n = 0 ∨ y.n = 0 then ⟨0, 0⟩ else if x.l = 3 ∨ y.l = 3 then ⟨3, x.n * y.n⟩
  else ⟨x.l, x.n * y.n⟩   -- (only used with i here)

example : comb4 (comb4 ⟨0, 1⟩ ⟨1, 1⟩) ⟨2, 1⟩ = ⟨2, 1⟩ ∧ comb4 ⟨0, 1⟩ (comb4 ⟨1, 1⟩ ⟨2, 1⟩) = ⟨0, 1⟩ := by
  decide

theorem absorbing_i_not_distributive :
    imul ⟨3, 1⟩ (comb4 ⟨0, 1⟩ ⟨1, 1⟩) ≠ comb4 (imul ⟨3, 1⟩ ⟨0, 1⟩) (imul ⟨3, 1⟩ ⟨1, 1⟩) := by decide

end pleccative.model_i
