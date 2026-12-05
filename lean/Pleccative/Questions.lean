/-
  Three open questions about subtraction and multiplication, settled as far as they can be.

  A) Subtraction. Define x − y as "whatever you add to y to get x".
     |2 − |1 has exactly one answer, |1.
     |1 − |2 has exactly two answers, +1 and −1. And no single-valued
     subtraction can pick one without playing favourites between + and −,
     because swapping + and − is a symmetry of the whole system.
     So |1 − |2 = ±1 is the honest answer.

  B) Combination. A binary associative "addition" is impossible (NoGo.lean).
     But a bracket-free n-ary combination is fine: a rule that only looks at the
     three totals. If it also ignores three-way cancellation (+t, −t, |t) and agrees
     with ordinary addition whenever only two signs show up, it has to be Balance.

  C) Multiplication. If the signs form a group (so you can divide) you can't keep
     (−)(−) = +. Something has to give.
-/
import Pleccative.Plane

set_option linter.unusedSimpArgs false

namespace Pleccative
open Arms

/-! ### A) subtraction -/

/-- `x` is a valid answer to `a − b` -/
def IsDiff (a b x : Arms) : Prop := b ⊙ x = a

/-- |2 − |1 = |1, and nothing else works -/
theorem plec2_sub_plec1 (x : Arms) : IsDiff (Q 2) (Q 1) x ↔ x = Q 1 := by
  unfold IsDiff
  constructor
  · intro h
    rw [← of_sgn_mag x] at h ⊢
    generalize x.sgn = s at h ⊢; generalize x.mag = c at h ⊢
    change of .plec 1 ⊙ of s c = of .plec 2 at h
    change of s c = of .plec 1
    rw [comb_of] at h
    rw [of_eq_of]
    cases s <;> simp only [reduceCtorEq, if_true, if_false] at h <;>
      (repeat' split at h) <;> simp_all [of_eq_of] <;> omega
  · rintro rfl; rfl

/-- |1 − |2 is +1 or −1, and nothing else -/
theorem plec1_sub_plec2 (x : Arms) : IsDiff (Q 1) (Q 2) x ↔ x = P 1 ∨ x = N 1 := by
  unfold IsDiff
  constructor
  · intro h
    rw [← of_sgn_mag x] at h ⊢
    generalize x.sgn = s at h ⊢; generalize x.mag = c at h ⊢
    change of .plec 2 ⊙ of s c = of .plec 1 at h
    change of s c = of .pos 1 ∨ of s c = of .neg 1
    rw [comb_of] at h
    rw [of_eq_of, of_eq_of]
    cases s <;> simp only [reduceCtorEq, if_true, if_false] at h <;>
      (repeat' split at h) <;> simp_all [of_eq_of] <;> omega
  · rintro (rfl | rfl) <;> rfl

/-- swap + and −, leave | alone -/
def swapPN : Sign → Sign
  | .pos => .neg
  | .neg => .pos
  | .plec => .plec

theorem swapPN_inj (a b : Sign) (h : swapPN a = swapPN b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **No fair single-valued subtraction.** If `sub` always returns a valid
    difference and doesn't care which of + and − you call "+", then it can't
    say what |1 − |2 is. -/
theorem no_fair_subtraction :
    ¬ ∃ sub : Arms → Arms → Arms,
        (∀ a b, IsDiff a b (sub a b) ∨ ¬ ∃ x, IsDiff a b x) ∧
        (∀ a b, sub (map swapPN a) (map swapPN b) = map swapPN (sub a b)) := by
  intro ⟨sub, hdiff, hsym⟩
  have hex : ∃ x, IsDiff (Q 1) (Q 2) x := ⟨P 1, rfl⟩
  have h1 : IsDiff (Q 1) (Q 2) (sub (Q 1) (Q 2)) := (hdiff _ _).resolve_right (by simpa using hex)
  have fix : sub (Q 1) (Q 2) = map swapPN (sub (Q 1) (Q 2)) := hsym (Q 1) (Q 2)
  rcases (plec1_sub_plec2 _).1 h1 with h | h <;> rw [h] at fix <;> exact absurd fix (by decide)

/-- going "below zero" on a ray always has two answers, one on each other ray -/
theorem undershoot {t u : Sign} (h : t ≠ u) {a b : Nat} (hab : a ≤ b) :
    of t b ⊙ of u (b - a) = of t a := by
  rw [comb_of]; simp [h]
  congr 1; omega

/-- crossing to another ray has exactly the one answer you'd expect:
    +3 − |2 = +5 (the |2 was acting like −2 against a positive) -/
example : IsDiff (P 3) (Q 2) (P 5) := rfl

/-! ### B) combination -/

/-- Balance in closed form: knock the smallest total off all three, then add -/
def balance (p : Pile) : Arms :=
  let m := min p.pos (min p.neg p.plec)
  (of .pos (p.pos - m) ⊙ of .neg (p.neg - m)) ⊙ of .plec (p.plec - m)

/-- **Balance is the only fair single-valued combination.**
    Suppose a rule `f` only looks at the totals, ignores three-way cancellation,
    and gives the ordinary answer whenever some sign is missing. Then f = Balance. -/
theorem balance_unique (f : Pile → Arms)
    (h3 : ∀ a b c t, f ⟨a + t, b + t, c + t⟩ = f ⟨a, b, c⟩)
    (h2 : ∀ a b c, (a = 0 ∨ b = 0 ∨ c = 0) →
      f ⟨a, b, c⟩ = (of .pos a ⊙ of .neg b) ⊙ of .plec c) :
    ∀ p, f p = balance p := by
  intro ⟨a, b, c⟩
  let m := min a (min b c)
  have e : (⟨a, b, c⟩ : Pile) = ⟨(a - m) + m, (b - m) + m, (c - m) + m⟩ := by
    simp only [Pile.mk.injEq]; omega
  calc f ⟨a, b, c⟩ = f ⟨(a - m) + m, (b - m) + m, (c - m) + m⟩ := congrArg f e
    _ = f ⟨a - m, b - m, c - m⟩ := h3 _ _ _ _
    _ = _ := h2 _ _ _ (by omega)

/-- and Balance gives the ordinary answer when a sign is missing -/
theorem balance_two (a b : Nat) : balance ⟨a, b, 0⟩ = of .pos a ⊙ of .neg b := by
  simp [balance]

/-- the example (|5) + 4 + (−4) gives −3, |5 or +3 depending on
    the brackets. All three sit in the hypersum, and Balance says |1. -/
example : InHyper ⟨4, 4, 5⟩ (N 3) ∧ InHyper ⟨4, 4, 5⟩ (Q 5) ∧ InHyper ⟨4, 4, 5⟩ (P 3) ∧
    balance ⟨4, 4, 5⟩ = Q 1 :=
  ⟨⟨0, 4, 1, rfl, rfl, rfl⟩, ⟨4, 0, 0, rfl, rfl, rfl⟩, ⟨0, 1, 4, rfl, rfl, rfl⟩, rfl⟩

/-! ### C) multiplication -/

/-- **You can't have division and keep (−)(−) = +.**
    Any associative sign product with + as identity, where | can be undone,
    forces (−)(−) ≠ +. (Three signs is odd; a "minus" wants to pair up.) -/
theorem no_group_with_minus (m : Sign → Sign → Sign)
    (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (idl : ∀ a, m .pos a = a) (idr : ∀ a, m a .pos = a)
    (inv : ∃ q, m .plec q = .pos) :
    m .neg .neg ≠ .pos := by
  intro hnn
  obtain ⟨q, hq⟩ := inv
  cases h : m .neg .plec
  · -- −·| = + ⇒ | = (−·−)·| = −·(−·|) = −
    have : Sign.plec = .neg := by
      calc Sign.plec = m .pos .plec := (idl _).symm
        _ = m (m .neg .neg) .plec := by rw [hnn]
        _ = m .neg (m .neg .plec) := assoc _ _ _
        _ = .neg := by rw [h, idr]
    exact absurd this (by decide)
  · -- −·| = − ⇒ | = −·(−·|) = −·− = +
    have : Sign.plec = .pos := by
      calc Sign.plec = m .pos .plec := (idl _).symm
        _ = m (m .neg .neg) .plec := by rw [hnn]
        _ = m .neg (m .neg .plec) := assoc _ _ _
        _ = .pos := by rw [h, hnn]
    exact absurd this (by decide)
  · -- −·| = | ⇒ − = −·(|·q) = (−·|)·q = |·q = +
    have : Sign.neg = .pos := by
      calc Sign.neg = m .neg .pos := (idr _).symm
        _ = m .neg (m .plec q) := by rw [hq]
        _ = m (m .neg .plec) q := (assoc _ _ _).symm
        _ = .pos := by rw [h, hq]
    exact absurd this (by decide)

end Pleccative
