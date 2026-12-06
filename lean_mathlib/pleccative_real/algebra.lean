/-
  One definition: the pleccative hyperfield.

  Ordinary addition can't be fixed (`no_assoc_addition`, `envelope_trivial`).
  What does work is a hyperfield: addition returns a set, it's associative
  as a set operation, every element has exactly one negative, and
  multiplication distributes. Add one thing, a "turn" w with w³ = 1 and w ≠ 1,
  and the three rays are x, w·x, w²·x. That's the whole axiom list.

  Theorems that hold in every pleccative hyperfield (so in K, in V, in F₄, and
  in anything anyone builds later):
  * `neg_one_mul_self`: (−1)·(−1) = 1
  * `neg_eq_neg_one_mul`: −x = (−1)·x
  * `turn_never_cancels`: 1 never cancels against w or w². So the stipulation
    "+1 cancels both −1 and |1" fails in every one of these structures, and
    the cyclic sign that was called "−" is never the real negative.
  * `minus_is_one_or_new`: the real −1 is either 1 itself (like K and F₄,
    where x + x ∋ 0) or a sign outside {1, w, w²}, and then there are six
    distinct signs ±1, ±w, ±w² (like V).
-/
import Mathlib

namespace pleccative_real

/-- **A pleccative hyperfield.** `add x y` is the set of possible sums. -/
structure plec_hyperfield (α : Type*) where
  zero : α
  one : α
  add : α → α → Set α
  mul : α → α → α
  neg : α → α
  turn : α
  -- the hypergroup part
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z t, (∃ v ∈ add x y, t ∈ add v z) ↔ (∃ v ∈ add y z, t ∈ add x v)
  zero_add : ∀ x, add zero x = {x}
  neg_iff : ∀ x y, zero ∈ add x y ↔ y = neg x
  reversible : ∀ x y z, z ∈ add x y → y ∈ add z (neg x)
  -- the multiplication part
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  zero_mul : ∀ x, mul zero x = zero
  mul_inv : ∀ x, x ≠ zero → ∃ y, mul x y = one
  zero_ne_one : zero ≠ one
  /-- distributivity (with inverses around, the inclusion gives set equality) -/
  distrib : ∀ a x y t, t ∈ add x y → mul a t ∈ add (mul a x) (mul a y)
  -- the three rays
  turn_cube : mul turn (mul turn turn) = one
  turn_ne_one : turn ≠ one

namespace plec_hyperfield

variable {α : Type*} (H : plec_hyperfield α)

theorem mul_one (x : α) : H.mul x H.one = x := by rw [H.mul_comm, H.one_mul]

theorem mul_zero (x : α) : H.mul x H.zero = H.zero := by rw [H.mul_comm, H.zero_mul]

theorem zero_mem_neg (x : α) : H.zero ∈ H.add x (H.neg x) := (H.neg_iff x _).2 rfl

theorem neg_neg (x : α) : H.neg (H.neg x) = x := by
  have h := H.zero_mem_neg x
  rw [H.add_comm] at h
  exact ((H.neg_iff _ _).1 h).symm

/-- (−1)·(−1) = 1, from distributivity alone -/
theorem neg_one_mul_self : H.mul (H.neg H.one) (H.neg H.one) = H.one := by
  have h := H.distrib (H.neg H.one) _ _ _ (H.zero_mem_neg H.one)
  rw [mul_zero, mul_one] at h
  rw [(H.neg_iff _ _).1 h, neg_neg]

/-- −x = (−1)·x -/
theorem neg_eq_neg_one_mul (x : α) : H.neg x = H.mul (H.neg H.one) x := by
  have h := H.distrib x _ _ _ (H.zero_mem_neg H.one)
  rw [mul_zero, mul_one] at h
  rw [← (H.neg_iff _ _).1 h, H.mul_comm]

theorem turn_sq_ne_one : H.mul H.turn H.turn ≠ H.one := by
  intro h
  apply H.turn_ne_one
  have := H.turn_cube
  rwa [h, mul_one] at this

/-- **The turn never cancels 1.** Neither w nor w² is −1. In pleccative terms:
    +1 doesn't cancel against |1 or against the cyclic "−1". Whichever
    structure you pick, one of the original stipulations has to go. -/
theorem turn_never_cancels :
    H.zero ∉ H.add H.one H.turn ∧ H.zero ∉ H.add H.one (H.mul H.turn H.turn) := by
  constructor
  · intro h
    rw [H.neg_iff] at h
    -- w = −1, so w² = 1
    apply turn_sq_ne_one H
    rw [h, neg_one_mul_self]
  · intro h
    rw [H.neg_iff] at h
    -- w² = −1, so w⁴ = 1, and w⁴ = w
    apply H.turn_ne_one
    have h4 : H.mul (H.mul H.turn H.turn) (H.mul H.turn H.turn) = H.one := by
      rw [h, neg_one_mul_self]
    calc H.turn = H.mul H.turn H.one := (mul_one H _).symm
      _ = H.mul H.turn (H.mul H.turn (H.mul H.turn H.turn)) := by rw [H.turn_cube]
      _ = H.mul (H.mul H.turn H.turn) (H.mul H.turn H.turn) := by
          rw [H.mul_assoc]
      _ = H.one := h4

/-- the cyclic signs 1, w, w² are three different things -/
theorem three_turns_distinct :
    H.one ≠ H.turn ∧ H.turn ≠ H.mul H.turn H.turn ∧ H.one ≠ H.mul H.turn H.turn := by
  refine ⟨fun h => H.turn_ne_one h.symm, fun h => ?_, fun h => turn_sq_ne_one H h.symm⟩
  apply H.turn_ne_one
  have := H.turn_cube
  rw [← h] at this
  -- w·w = w gives w = 1 after cancelling, and w³ = w·w = w
  rw [← h] at this
  exact this

/-- **Where the minus sign goes.** The real −1 is never w or w². So either −1 = 1
    (characteristic-2 style: every x has x + x ∋ 0, like K and F₄), or −1 is a
    fourth sign and ±1, ±w, ±w² are six different signs (like V). -/
theorem minus_is_one_or_new :
    H.neg H.one = H.one ∨
      (H.neg H.one ≠ H.one ∧ H.neg H.one ≠ H.turn ∧ H.neg H.one ≠ H.mul H.turn H.turn) := by
  by_cases h : H.neg H.one = H.one
  · exact Or.inl h
  · right
    refine ⟨h, fun e => ?_, fun e => ?_⟩
    · exact (turn_never_cancels H).1 ((H.neg_iff _ _).2 e.symm)
    · exact (turn_never_cancels H).2 ((H.neg_iff _ _).2 e.symm)

/-- in the second case the six signs really are six -/
theorem six_signs (h : H.neg H.one ≠ H.one) :
    [H.one, H.turn, H.mul H.turn H.turn, H.neg H.one, H.mul (H.neg H.one) H.turn,
      H.mul (H.neg H.one) (H.mul H.turn H.turn)].Nodup := by
  set n := H.neg H.one with hn
  set w := H.turn with hw
  set w2 := H.mul w w with hw2
  obtain ⟨d1, d2, d3⟩ := three_turns_distinct H
  obtain ⟨-, e1, e2⟩ := (minus_is_one_or_new H).resolve_left h
  have ww2 : H.mul w w2 = H.one := H.turn_cube
  have w2w : H.mul w2 w = H.one := by rw [H.mul_comm]; exact ww2
  have w2w2 : H.mul w2 w2 = w := by
    calc H.mul w2 w2 = H.mul (H.mul w w) w2 := rfl
      _ = H.mul w (H.mul w w2) := H.mul_assoc _ _ _
      _ = w := by rw [ww2, mul_one]
  have nn : H.mul n n = H.one := neg_one_mul_self H
  -- multiply on the right by w2 / by w
  have by_w2 : ∀ a b, a = b → H.mul a w2 = H.mul b w2 := fun a b e => by rw [e]
  have by_w : ∀ a b, a = b → H.mul a w = H.mul b w := fun a b e => by rw [e]
  have cn : ∀ a b, H.mul n a = H.mul n b → a = b := by
    intro a b e
    have := congrArg (H.mul n) e
    rwa [← H.mul_assoc, ← H.mul_assoc, nn, H.one_mul, H.one_mul] at this
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    List.nodup_nil, and_true]
  refine ⟨⟨d1, d3, fun e => h e.symm, ?_, ?_⟩, ⟨d2, fun e => e1 e.symm, ?_, ?_⟩,
    ⟨fun e => e2 e.symm, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩
  · intro e; have := by_w2 _ _ e
    rw [H.one_mul, H.mul_assoc, ww2, mul_one] at this; exact e2 this.symm
  · intro e; have := by_w _ _ e
    rw [H.one_mul, H.mul_assoc, w2w, mul_one] at this; exact e1 this.symm
  · intro e; have := by_w2 _ _ e
    rw [ww2, H.mul_assoc, ww2, mul_one] at this; exact h this.symm
  · intro e; have := by_w _ _ e
    rw [H.mul_assoc, w2w, mul_one] at this; exact e2 this.symm
  · intro e; have := by_w2 _ _ e
    rw [w2w2, H.mul_assoc, ww2, mul_one] at this; exact e1 this.symm
  · intro e; have := by_w _ _ e
    rw [w2w, H.mul_assoc, w2w, mul_one] at this; exact h this.symm
  · intro e; exact d1 (cn _ _ (by rw [mul_one]; exact e))
  · intro e; exact d3 (cn _ _ (by rw [mul_one]; exact e))
  · intro e; exact d2 (cn _ _ e)

end plec_hyperfield

end pleccative_real
