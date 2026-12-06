/-
  fixing the models that came out ⚠️ or ❌ in the audit

  * D: keep the whole pile as the state. then the result can't depend on order
    (`d_order_free`), nothing about the cancellation is lost (the possible results
    are a function of the state), and the worked example's real answers are
    |9 (left to right), |5 (Balance), or anything in {|1, |3, |5, |7, |9}.
  * H: multiplication can be made associative (pleccatives win: `h_mul_assoc`), but
    NO multiplication that's ordinary on ordinary numbers distributes over H's
    addition on both sides (`h_no_distributive`). so that half can't be fixed.
  * I: read i·r as the size of the uncertainty. report a pile as
    (Balance, i·smallest total). (+r, −r, |r) ↦ (0, i·r), exactly the stipulation;
    it's order-free, agrees with ⊙ when a sign is missing, and rotating every sign
    rotates the answer (`i_rotate`) and scaling scales it (`i_scale`).
  * multivalued product: weak associativity is the best you can do with + as 1
    (`completions`), dropping + as 1 allows strict associativity (example below), and
    changing H(|,−) to {+} gives the cyclic table, which is strictly associative.
-/
import pleccative.models.model_misc

set_option linter.unusedSimpArgs false

namespace pleccative.model_fixes
open arms

/-! ### D: the pile as the state -/

def totals : List arms → pile
  | [] => ⟨0, 0, 0⟩
  | x :: xs => raw x + totals xs

theorem totals_append (xs ys : List arms) : totals (xs ++ ys) = totals xs + totals ys := by
  induction xs with
  | nil => cases ys <;> simp [totals] <;> apply pile.ext' <;> simp
  | cons x xs ih => simp only [List.cons_append, totals, ih]; apply pile.ext' <;> simp <;> omega

theorem d_order_free (xs ys : List arms) : totals (xs ++ ys) = totals (ys ++ xs) := by
  rw [totals_append, totals_append]; apply pile.ext' <;> simp <;> omega

/-- the worked example: the state is (5, 4, 10) whichever order you go in -/
example : totals [plus 5, minus 4, plec 10] = ⟨5, 4, 10⟩ ∧
    totals [plec 10, plus 5, minus 4] = ⟨5, 4, 10⟩ := by decide

/-- and the answers it allows: Balance is |5, left-to-right is |9, both are possible -/
example : balance ⟨5, 4, 10⟩ = plec 5 ∧ (plus 5 ⊙ minus 4) ⊙ plec 10 = plec 9 ∧
    in_hyper ⟨5, 4, 10⟩ (plec 5) ∧ in_hyper ⟨5, 4, 10⟩ (plec 9) :=
  ⟨by decide, by decide, ⟨2, 3, 2, rfl, rfl, rfl⟩, ⟨4, 1, 0, rfl, rfl, rfl⟩⟩

/-- the old charged state forgot things; the pile doesn't: different piles stay different -/
example : totals [plus 2, minus 1] ≠ totals [plus 3, minus 2] := by decide

/-! ### H: associative yes, distributive no -/

open model_h

/-- is it a pleccative? -/
def isq : hnum → Bool | .r _ => false | .q _ => true
/-- its size -/
def hs : hnum → Nat | .r x => x.natAbs | .q k => k + 1
/-- its value if it's an ordinary number -/
def hv : hnum → Int | .r x => x | .q _ => 0
/-- the pleccative of size n (0 if n = 0) -/
def mkq (n : Nat) : hnum := if n = 0 then .r 0 else .q (n - 1)

/-- pleccatives win: anything × pleccative is the pleccative of the product of sizes
    (zero still absorbs); ordinary × ordinary is ordinary -/
def hmul (x y : hnum) : hnum := if isq x || isq y then mkq (hs x * hs y) else .r (hv x * hv y)

theorem hnum_ext {x y : hnum} (h1 : isq x = isq y) (h2 : hs x = hs y) (h3 : hv x = hv y) : x = y := by
  cases x <;> cases y <;> simp_all [isq, hs, hv]

theorem isq_mkq (n : Nat) : isq (mkq n) = decide (n ≠ 0) := by
  unfold mkq; split <;> simp_all [isq]
theorem hs_mkq (n : Nat) : hs (mkq n) = n := by
  unfold mkq; split <;> simp_all [hs]; omega
theorem hv_mkq (n : Nat) : hv (mkq n) = 0 := by unfold mkq; split <;> rfl

theorem isq_hmul (x y : hnum) : isq (hmul x y) = ((isq x || isq y) && decide (hs x * hs y ≠ 0)) := by
  unfold hmul
  split
  · rename_i h; rw [isq_mkq, h]; rfl
  · rename_i h; simp only [Bool.not_eq_true] at h; rw [h]; rfl
theorem hs_hmul (x y : hnum) : hs (hmul x y) = hs x * hs y := by
  unfold hmul; split
  · exact hs_mkq _
  · cases x <;> cases y <;> simp_all [isq, hs, hv, Int.natAbs_mul]
theorem hv_hmul (x y : hnum) : hv (hmul x y) = if isq x || isq y then 0 else hv x * hv y := by
  unfold hmul
  split
  · rw [hv_mkq]
  · rfl

theorem hs_zero_of_not_isq {x : hnum} (h : isq x = false) (h0 : hs x = 0) : hv x = 0 := by
  cases x <;> simp_all [isq, hs, hv]

theorem h_mul_comm (x y : hnum) : hmul x y = hmul y x := by
  unfold hmul; rw [Bool.or_comm, Nat.mul_comm, Int.mul_comm]

theorem h_mul_assoc (x y z : hnum) : hmul (hmul x y) z = hmul x (hmul y z) := by
  apply hnum_ext
  · simp only [isq_hmul, hs_hmul]
    generalize isq x = p; generalize isq y = q; generalize isq z = r
    generalize hs x = a; generalize hs y = b; generalize hs z = c
    cases p <;> cases q <;> cases r <;>
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
      simp [ha, hb, hc, Nat.mul_eq_zero]
  · simp only [hs_hmul, Nat.mul_assoc]
  · simp only [hv_hmul, isq_hmul, hs_hmul]
    generalize isq x = p; generalize isq y = q; generalize isq z = r
    generalize hs x = a; generalize hs y = b; generalize hs z = c
    cases p <;> cases q <;> cases r <;>
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
      simp [ha, hb, hc, Nat.mul_eq_zero, Int.mul_assoc]

/-- one is still a multiplicative identity, and it's ordinary on ordinary numbers -/
example (x : hnum) : hmul (.r 1) x = x := by
  cases x with
  | r y => simp [hmul, isq, hv]
  | q b => simp [hmul, isq, hs, mkq]

/-- **no multiplication that's ordinary on ordinary numbers distributes (both sides)
    over H's addition** -/
theorem h_no_distributive (g : hnum → hnum → hnum)
    (hr : ∀ x y : Int, g (.r x) (.r y) = .r (x * y))
    (hl : ∀ x y z, g x (add y z) = add (g x y) (g x z))
    (hrt : ∀ x y z, g (add y z) x = add (g y x) (g z x)) : False := by
  -- 0 × |1 = 0×|1 + 0×|1 forces 0 × |1 to be ordinary
  have h0 := hrt (.q 0) (.r 0) (.r 0)
  rw [show add (.r 0) (.r 0) = .r 0 from rfl] at h0
  -- 1 × |1 and (−1) × |1 must be pleccative
  have h1 := hl (.r 1) (.r 1) (.q 0)
  have h2 := hl (.r (-1)) (.r 1) (.q 0)
  rw [show add (.r 1) (.q 0) = .q 0 from rfl, hr] at h1 h2
  -- (1 + (−1)) × |1 = 1×|1 + (−1)×|1
  have h3 := hrt (.q 0) (.r 1) (.r (-1))
  rw [show add (.r 1) (.r (-1)) = .r 0 from rfl] at h3
  clear hl hrt hr
  generalize g (.r 0) (.q 0) = v at h0 h3
  generalize g (.r 1) (.q 0) = a at h1 h3
  generalize g (.r (-1)) (.q 0) = b at h2 h3
  cases v <;> cases a <;> cases b <;>
    simp only [add, hnum.r.injEq, hnum.q.injEq, reduceCtorEq] at h0 h1 h2 h3 <;> omega

/-! ### I: i·r as uncertainty -/

def radius (p : pile) : Nat := min p.pos (min p.neg p.plec)

/-- the completed model I: (Balance, i·radius) -/
def icomb (p : pile) : arms × Nat := (balance p, radius p)

/-- the stipulated rule: +r, −r, |r together give i·r -/
theorem i_stipulation (r : Nat) : icomb ⟨r, r, r⟩ = (zero, r) := by
  simp [icomb, balance, radius]

/-- with a sign missing there's no uncertainty and it's ordinary pleccative addition -/
theorem i_two_signs (a b : Nat) : icomb ⟨a, b, 0⟩ = (of .pos a ⊙ of .neg b, 0) := by
  simp [icomb, balance_two, radius]

/-- order-free: it only looks at the totals -/
example (xs ys : List arms) : icomb (totals (xs ++ ys)) = icomb (totals (ys ++ xs)) := by
  rw [d_order_free]

/-- the earlier example: +5, −4, |10 is |5 give or take i·4 -/
example : icomb ⟨5, 4, 10⟩ = (plec 5, 4) := by decide

/-- three terms, one of them zero: order doesn't matter -/
theorem shuffle3 (a b c : arms) (h : a = zero ∨ b = zero ∨ c = zero) :
    (a ⊙ b) ⊙ c = (c ⊙ a) ⊙ b := by
  rcases h with rfl | rfl | rfl
  · simp [comb_comm]
  · simp [comb_comm]
  · simp

/-- rotating every sign (multiplying by |1) rotates the answer -/
theorem i_rotate (p : pile) :
    icomb ⟨p.neg, p.plec, p.pos⟩ = (arms.mul (plec 1) (balance p), radius p) := by
  simp only [icomb, radius, balance]
  refine Prod.ext ?_ ?_
  · simp only
    have hm : min p.neg (min p.plec p.pos) = min p.pos (min p.neg p.plec) := by omega
    rw [hm]
    have hz0 : p.pos - min p.pos (min p.neg p.plec) = 0 ∨ p.neg - min p.pos (min p.neg p.plec) = 0 ∨
        p.plec - min p.pos (min p.neg p.plec) = 0 := by omega
    generalize min p.pos (min p.neg p.plec) = m at hz0 ⊢
    -- multiplying by |1 is the relabelling + → |, − → +, | → −
    have key : ∀ x : arms, arms.mul (plec 1) x = map (fun t => sign.plec * t) x := by
      intro x; rw [← of_sgn_mag x]; generalize x.sgn = s; generalize x.mag = n
      rw [map_of]; cases n with
      | zero => rfl
      | succ k => rw [code.mul_of_of _ _ _ _ (by decide) (Nat.succ_pos k), Nat.one_mul]
    rw [key, map_comb _ (fun a b h => sign.mul_left_cancel h), map_comb _ (fun a b h => sign.mul_left_cancel h),
      map_of, map_of, map_of]
    show (of .pos (p.neg - m) ⊙ of .neg (p.plec - m)) ⊙ of .plec (p.pos - m) =
      (of .plec (p.pos - m) ⊙ of .pos (p.neg - m)) ⊙ of .neg (p.plec - m)
    apply shuffle3
    rcases hz0 with h | h | h
    · right; right; rw [h]; rfl
    · left; rw [h]; rfl
    · right; left; rw [h]; rfl
  · simp only; omega

/-- scaling every number by k scales both parts -/
theorem i_scale (k : Nat) (p : pile) :
    icomb ⟨k * p.pos, k * p.neg, k * p.plec⟩ = (scale k (balance p), k * radius p) := by
  simp only [icomb, radius, balance, Nat.mul_min_mul_left]
  refine Prod.ext ?_ rfl
  simp only [scale_comb, scale_of, Nat.mul_sub]

/-! ### the multivalued product: the three ways out -/

open model_misc in
/-- route 2: without + as 1, strict associativity is possible (the simplest example
    sends almost everything to +, which is why it's not very useful) -/
def degenerate : sign → sign → sset
  | .neg, .plec => single .pos
  | .plec, .neg => ⟨true, true, false⟩
  | .plec, .plec => single .plec
  | _, _ => single .pos

open model_misc in
theorem route2 : strict_b degenerate = true := by decide

open model_misc in
/-- route 3: change H(|,−) to {+}: that's the cyclic table, strictly associative -/
def cyclic_sets (a b : sign) : sset := single (a * b)

open model_misc in
theorem route3 : strict_b cyclic_sets = true ∧ cyclic_sets .neg .plec = single .pos ∧
    cyclic_sets .plec .neg = single .pos := by decide

end pleccative.model_fixes
