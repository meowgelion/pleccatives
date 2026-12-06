/-
  The arms: three rays glued at one zero.

  Plain Lean 4, no Mathlib, so anyone can build it in a minute.
  Magnitudes are natural numbers here (the "integer arms"). The real-number
  versions of the same statements are proved in `tests/lean_mathlib/` (with Mathlib);
  everything in this file is linear arithmetic, so `omega` does the heavy lifting.

  Encoding: `ray s k` means the number on ray `s` with magnitude `k + 1`.
  That way there is exactly one zero and no proof fields floating around,
  and `DecidableEq` comes for free.
-/

namespace pleccative

inductive sign where
  | pos   -- the + ray
  | neg   -- the − ray
  | plec  -- the | ray (pleccative)
  deriving DecidableEq, Repr

inductive arms where
  | zero : arms
  | ray  : sign → Nat → arms
  deriving DecidableEq, Repr

namespace arms

/-- size of a number (distance from zero along its ray) -/
def mag : arms → Nat
  | zero    => 0
  | ray _ k => k + 1

/-- build a number from a sign and an ordinary magnitude -/
def of (s : sign) : Nat → arms
  | 0     => zero
  | n + 1 => ray s n

/-- shorthands that read like the doc: `plus 3` is +3, `minus 3` is −3, `plec 3` is |3 -/
abbrev plus (n : Nat) : arms := of .pos n
abbrev minus (n : Nat) : arms := of .neg n
abbrev plec (n : Nat) : arms := of .plec n

/-- The arms combination. Same ray: magnitudes add. Different rays:
    the bigger one wins by the difference, a tie is zero. -/
def comb : arms → arms → arms
  | zero, y => y
  | ray s a, zero => ray s a
  | ray s a, ray t b =>
    if s = t then ray s (a + b + 1)
    else if b < a then ray s (a - b - 1)
    else if a < b then ray t (b - a - 1)
    else zero

infixl:65 " ⊙ " => comb

/-! ### sanity checks against the examples in the compendium -/

example : plec 2 ⊙ plec 3 = plec 5 := rfl
example : plus 5 ⊙ plec 7 = plec 2 := rfl
example : minus 5 ⊙ plus 3 = minus 2 := rfl
example : plus 4 ⊙ minus 4 = zero := rfl
example : plus 4 ⊙ plec 4 = zero := rfl

/-! ### the easy laws -/

@[simp] theorem zero_comb (x : arms) : zero ⊙ x = x := by
  cases x <;> rfl

@[simp] theorem comb_zero (x : arms) : x ⊙ zero = x := by
  cases x <;> rfl

theorem comb_comm (x y : arms) : x ⊙ y = y ⊙ x := by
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
theorem not_assoc : (plus 1 ⊙ minus 1) ⊙ plec 1 ≠ plus 1 ⊙ (minus 1 ⊙ plec 1) := by decide

/-- and the actual values, for the record -/
example : (plus 1 ⊙ minus 1) ⊙ plec 1 = plec 1 := rfl
example : plus 1 ⊙ (minus 1 ⊙ plec 1) = plus 1 := rfl

/-- `of` behaves: its magnitude is what you asked for -/
@[simp] theorem mag_of (s : sign) (n : Nat) : (of s n).mag = n := by
  cases n <;> rfl

/-- +1 has two different "opposites". This one fact is the whole story. -/
theorem two_inverses : plus 1 ⊙ minus 1 = zero ∧ plus 1 ⊙ plec 1 = zero ∧ minus 1 ≠ plec 1 := by
  decide

/-- so you can't divide: `plus 1 ⊙ x = zero` has two solutions -/
theorem not_cancellative : ∃ x y, plus 1 ⊙ x = plus 1 ⊙ y ∧ x ≠ y :=
  ⟨minus 1, plec 1, by decide, by decide⟩

end arms
end pleccative
