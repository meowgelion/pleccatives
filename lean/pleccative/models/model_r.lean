/-
  compendium model R: binary-tagged reals

  elements (a, b) with a a number and b ∈ {0, 1} (b = 1 written a′).
    (a,b) ⊕ (c,d) = ((a+c)(−1)^(b+d), bd)
    (a,b) ⊗ (c,d) = (ac(−1)^(b+d), bd)
  numbers are integers here; every claim below is an identity or a single
  counterexample, so it transfers to the reals unchanged.

  verdict: consistent (it's a concrete construction) and every property the
  compendium states is confirmed, including all four counterexamples.
-/
import pleccative.bit_widths

namespace pleccative.model_r

structure rnum where
  a : Int
  primed : Bool
  deriving DecidableEq, Repr

/-- (−1)^(b+d) for b, d ∈ {0,1} -/
def sg (b d : Bool) : Int := if xor b d then -1 else 1

def add (x y : rnum) : rnum := ⟨(x.a + y.a) * sg x.primed y.primed, x.primed && y.primed⟩
def mul (x y : rnum) : rnum := ⟨x.a * y.a * sg x.primed y.primed, x.primed && y.primed⟩

def u (n : Int) : rnum := ⟨n, false⟩   -- n
def p (n : Int) : rnum := ⟨n, true⟩    -- n′

theorem add_comm (x y : rnum) : add x y = add y x := by
  cases x with | mk a b => cases y with | mk c d =>
  cases b <;> cases d <;> simp [add, sg, Int.add_comm]

theorem mul_comm (x y : rnum) : mul x y = mul y x := by
  cases x with | mk a b => cases y with | mk c d =>
  cases b <;> cases d <;> simp [mul, sg, Int.mul_comm]

/-- each tag on its own is ordinary arithmetic -/
theorem copies_ordinary (a c : Int) :
    add (u a) (u c) = u (a + c) ∧ mul (u a) (u c) = u (a * c) ∧
    add (p a) (p c) = p (a + c) ∧ mul (p a) (p c) = p (a * c) := by
  simp [add, mul, u, p, sg]

/-- the compendium's counterexamples, all confirmed -/
theorem counterexamples :
    add (add (p 1) (u 1)) (u 1) = u (-1) ∧ add (p 1) (add (u 1) (u 1)) = u (-3) ∧
    mul (mul (p 1) (p 1)) (u 1) = u (-1) ∧ mul (p 1) (mul (p 1) (u 1)) = u 1 ∧
    mul (u 1) (add (p 1) (u 1)) = u (-2) ∧ add (mul (u 1) (p 1)) (mul (u 1) (u 1)) = u 0 := by
  decide

theorem zeros : mul (p 0) (p 0) = p 0 ∧ mul (p 0) (u 0) = u 0 ∧ ∀ x, mul (u 0) x = u 0 := by
  refine ⟨by decide, by decide, ?_⟩
  intro x; cases x with | mk c d => cases d <;> simp [mul, u, sg]

/-- no additive identity -/
theorem no_add_identity (e : rnum) : ∃ x, add x e ≠ x := by
  cases e with | mk ea et =>
  cases et
  · exact ⟨p 1, by simp [add, p, sg]⟩
  · by_cases h : ea = 0
    · subst h; exact ⟨u 1, by simp [add, u, sg]⟩
    · exact ⟨p 0, by simp [add, p, sg, h]⟩

/-- no multiplicative identity -/
theorem no_mul_identity (e : rnum) : ∃ x, mul x e ≠ x := by
  cases e with | mk ea et =>
  cases et
  · exact ⟨p 1, by simp [mul, p, sg]⟩
  · by_cases h : ea = 1
    · subst h; exact ⟨u 1, by simp [mul, u, sg]⟩
    · exact ⟨p 1, by simp [mul, p, sg]; omega⟩

end pleccative.model_r
