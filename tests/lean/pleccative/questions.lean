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
import pleccative.plane

set_option linter.unusedSimpArgs false

namespace pleccative
open arms

/-! ### A) subtraction -/

/-- `x` is a valid answer to `a − b` -/
def is_diff (a b x : arms) : Prop := b ⊙ x = a

/-- |2 − |1 = |1, and nothing else works -/
theorem plec2_sub_plec1 (x : arms) : is_diff (plec 2) (plec 1) x ↔ x = plec 1 := by
  unfold is_diff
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
theorem plec1_sub_plec2 (x : arms) : is_diff (plec 1) (plec 2) x ↔ x = plus 1 ∨ x = minus 1 := by
  unfold is_diff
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
def swap_pn : sign → sign
  | .pos => .neg
  | .neg => .pos
  | .plec => .plec

theorem swap_pn_inj (a b : sign) (h : swap_pn a = swap_pn b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **No fair single-valued subtraction.** If `sub` always returns a valid
    difference and doesn't care which of + and − you call "+", then it can't
    say what |1 − |2 is. -/
theorem no_fair_subtraction :
    ¬ ∃ sub : arms → arms → arms,
        (∀ a b, is_diff a b (sub a b) ∨ ¬ ∃ x, is_diff a b x) ∧
        (∀ a b, sub (map swap_pn a) (map swap_pn b) = map swap_pn (sub a b)) := by
  intro ⟨sub, hdiff, hsym⟩
  have hex : ∃ x, is_diff (plec 1) (plec 2) x := ⟨plus 1, rfl⟩
  have h1 : is_diff (plec 1) (plec 2) (sub (plec 1) (plec 2)) := (hdiff _ _).resolve_right (by simpa using hex)
  have fix : sub (plec 1) (plec 2) = map swap_pn (sub (plec 1) (plec 2)) := hsym (plec 1) (plec 2)
  rcases (plec1_sub_plec2 _).1 h1 with h | h <;> rw [h] at fix <;> exact absurd fix (by decide)

/-- going "below zero" on a ray always has two answers, one on each other ray -/
theorem undershoot {t u : sign} (h : t ≠ u) {a b : Nat} (hab : a ≤ b) :
    of t b ⊙ of u (b - a) = of t a := by
  rw [comb_of]; simp [h]
  congr 1; omega

/-- crossing to another ray has exactly the one answer you'd expect:
    +3 − |2 = +5 (the |2 was acting like −2 against a positive) -/
example : is_diff (plus 3) (plec 2) (plus 5) := rfl

/-! ### B) combination -/

/-- Balance in closed form: knock the smallest total off all three, then add -/
def balance (p : pile) : arms :=
  let m := min p.pos (min p.neg p.plec)
  (of .pos (p.pos - m) ⊙ of .neg (p.neg - m)) ⊙ of .plec (p.plec - m)

/-- **Balance is the only fair single-valued combination.**
    Suppose a rule `f` only looks at the totals, ignores three-way cancellation,
    and gives the ordinary answer whenever some sign is missing. Then f = Balance. -/
theorem balance_unique (f : pile → arms)
    (h3 : ∀ a b c t, f ⟨a + t, b + t, c + t⟩ = f ⟨a, b, c⟩)
    (h2 : ∀ a b c, (a = 0 ∨ b = 0 ∨ c = 0) →
      f ⟨a, b, c⟩ = (of .pos a ⊙ of .neg b) ⊙ of .plec c) :
    ∀ p, f p = balance p := by
  intro ⟨a, b, c⟩
  let m := min a (min b c)
  have e : (⟨a, b, c⟩ : pile) = ⟨(a - m) + m, (b - m) + m, (c - m) + m⟩ := by
    simp only [pile.mk.injEq]; omega
  calc f ⟨a, b, c⟩ = f ⟨(a - m) + m, (b - m) + m, (c - m) + m⟩ := congrArg f e
    _ = f ⟨a - m, b - m, c - m⟩ := h3 _ _ _ _
    _ = _ := h2 _ _ _ (by omega)

/-- and Balance gives the ordinary answer when a sign is missing -/
theorem balance_two (a b : Nat) : balance ⟨a, b, 0⟩ = of .pos a ⊙ of .neg b := by
  simp [balance]

/-- the example (|5) + 4 + (−4) gives −3, |5 or +3 depending on
    the brackets. All three sit in the hypersum, and Balance says |1. -/
example : in_hyper ⟨4, 4, 5⟩ (minus 3) ∧ in_hyper ⟨4, 4, 5⟩ (plec 5) ∧ in_hyper ⟨4, 4, 5⟩ (plus 3) ∧
    balance ⟨4, 4, 5⟩ = plec 1 :=
  ⟨⟨0, 4, 1, rfl, rfl, rfl⟩, ⟨4, 0, 0, rfl, rfl, rfl⟩, ⟨0, 1, 4, rfl, rfl, rfl⟩, rfl⟩

/-! ### C) multiplication -/

/-- **You can't have division and keep (−)(−) = +.**
    Any associative sign product with + as identity, where | can be undone,
    forces (−)(−) ≠ +. (Three signs is odd; a "minus" wants to pair up.) -/
theorem no_group_with_minus (m : sign → sign → sign)
    (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (idl : ∀ a, m .pos a = a) (idr : ∀ a, m a .pos = a)
    (inv : ∃ q, m .plec q = .pos) :
    m .neg .neg ≠ .pos := by
  intro hnn
  obtain ⟨q, hq⟩ := inv
  cases h : m .neg .plec
  · -- −·| = + ⇒ | = (−·−)·| = −·(−·|) = −
    have : sign.plec = .neg := by
      calc sign.plec = m .pos .plec := (idl _).symm
        _ = m (m .neg .neg) .plec := by rw [hnn]
        _ = m .neg (m .neg .plec) := assoc _ _ _
        _ = .neg := by rw [h, idr]
    exact absurd this (by decide)
  · -- −·| = − ⇒ | = −·(−·|) = −·− = +
    have : sign.plec = .pos := by
      calc sign.plec = m .pos .plec := (idl _).symm
        _ = m (m .neg .neg) .plec := by rw [hnn]
        _ = m .neg (m .neg .plec) := assoc _ _ _
        _ = .pos := by rw [h, hnn]
    exact absurd this (by decide)
  · -- −·| = | ⇒ − = −·(|·q) = (−·|)·q = |·q = +
    have : sign.neg = .pos := by
      calc sign.neg = m .neg .pos := (idr _).symm
        _ = m .neg (m .plec q) := by rw [hq]
        _ = m (m .neg .plec) q := (assoc _ _ _).symm
        _ = .pos := by rw [h, hq]
    exact absurd this (by decide)

end pleccative
