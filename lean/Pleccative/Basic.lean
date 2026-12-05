/-
  The Arms: three rays glued at one zero.

  Plain Lean 4, no Mathlib, so anyone can build it in a minute.
  Magnitudes are natural numbers here (the "integer Arms"). The real-number
  versions of the same statements are argued on paper in the docs folder;
  everything in this file is linear arithmetic, so `omega` does the heavy lifting.

  Encoding: `ray s k` means the number on ray `s` with magnitude `k + 1`.
  That way there is exactly one zero and no proof fields floating around,
  and `DecidableEq` comes for free.
-/

namespace Pleccative

inductive Sign where
  | pos   -- the + ray
  | neg   -- the − ray
  | plec  -- the | ray (pleccative)
  deriving DecidableEq, Repr

inductive Arms where
  | zero : Arms
  | ray  : Sign → Nat → Arms
  deriving DecidableEq, Repr

namespace Arms

/-- size of a number (distance from zero along its ray) -/
def mag : Arms → Nat
  | zero    => 0
  | ray _ k => k + 1

/-- build a number from a sign and an ordinary magnitude -/
def of (s : Sign) : Nat → Arms
  | 0     => zero
  | n + 1 => ray s n

/-- shorthands that read like the doc: `P 3` is +3, `N 3` is −3, `Q 3` is |3 -/
abbrev P (n : Nat) : Arms := of .pos n
abbrev N (n : Nat) : Arms := of .neg n
abbrev Q (n : Nat) : Arms := of .plec n

/-- The Arms combination. Same ray: magnitudes add. Different rays:
    the bigger one wins by the difference, a tie is zero. -/
def comb : Arms → Arms → Arms
  | zero, y => y
  | ray s a, zero => ray s a
  | ray s a, ray t b =>
    if s = t then ray s (a + b + 1)
    else if b < a then ray s (a - b - 1)
    else if a < b then ray t (b - a - 1)
    else zero

infixl:65 " ⊙ " => comb

/-! ### sanity checks against the examples in the compendium -/

example : Q 2 ⊙ Q 3 = Q 5 := rfl
example : P 5 ⊙ Q 7 = Q 2 := rfl
example : N 5 ⊙ P 3 = N 2 := rfl
example : P 4 ⊙ N 4 = zero := rfl
example : P 4 ⊙ Q 4 = zero := rfl

/-! ### the easy laws -/

@[simp] theorem zero_comb (x : Arms) : zero ⊙ x = x := by
  cases x <;> rfl

@[simp] theorem comb_zero (x : Arms) : x ⊙ zero = x := by
  cases x <;> rfl

theorem comb_comm (x y : Arms) : x ⊙ y = y ⊙ x := by
  cases x with
  | zero => simp
  | ray s a =>
    cases y with
    | zero => simp
    | ray t b =>
      simp only [comb]
      by_cases h : s = t
      · subst h; simp; omega
      · have h' : t ≠ s := fun e => h e.symm
        simp only [h, h', if_false]
        by_cases h1 : b < a <;> by_cases h2 : a < b <;> simp [h1, h2] <;> omega

/-- the counterexample from the compendium: brackets matter -/
theorem not_assoc : (P 1 ⊙ N 1) ⊙ Q 1 ≠ P 1 ⊙ (N 1 ⊙ Q 1) := by decide

/-- and the actual values, for the record -/
example : (P 1 ⊙ N 1) ⊙ Q 1 = Q 1 := rfl
example : P 1 ⊙ (N 1 ⊙ Q 1) = P 1 := rfl

/-- `of` behaves: its magnitude is what you asked for -/
@[simp] theorem mag_of (s : Sign) (n : Nat) : (of s n).mag = n := by
  cases n <;> rfl

/-- +1 has two different "opposites". This one fact is the whole story. -/
theorem two_inverses : P 1 ⊙ N 1 = zero ∧ P 1 ⊙ Q 1 = zero ∧ N 1 ≠ Q 1 := by
  decide

/-- so you can't divide: `P 1 ⊙ x = zero` has two solutions -/
theorem not_cancellative : ∃ x y, P 1 ⊙ x = P 1 ⊙ y ∧ x ≠ y :=
  ⟨N 1, Q 1, by decide, by decide⟩

end Arms
end Pleccative
