/-
  Reciprocals, fractions, powers and roots, with the cyclic product.

  The cyclic product multiplies sizes and adds signs as thirds of a turn
  (+ is 0, | is 1, − is 2). With real sizes that's enough to divide, so:

  * every nonzero number has exactly one reciprocal, `1/(s·a) = s⁻¹·(1/a)`.
    `1/|2 = −½` and `1/−2 = |½` (`mul_recip`, `recip_unique`).
  * fractions add the school way, `a/b ⊙ c/d = (ad ⊙ bc)/(bd)`, and are equal
    exactly when the cross products are (`frac_add`, `frac_eq`). That's the
    product distributing over ⊙ (`mul_comb`).
  * whole powers are `(s·a)ⁿ = sⁿ·aⁿ`, with the sign going round every three
    steps (`pow_of`).
  * n-th roots: if 3 doesn't divide n, every number has exactly one n-th root
    (`root_unique`, `root_exists`). If 3 divides n, only positive numbers have
    n-th roots, and then exactly three, one on each ray (`roots_three`,
    `no_root_off_pos`).
  * so `|1` has no rational powers that keep the exponent law: `|^(1/3)` would
    have to cube to `|1`, and every cube is positive (`no_rational_powers`).
-/
import pleccative_real.arms
import pleccative_real.signs

namespace pleccative_real
open pleccative (sign)

/-! ### the product -/

/-- the cyclic product: signs add as thirds, sizes multiply -/
noncomputable def mul (x y : num) : num := of (smul x.1 y.1) (x.2 * y.2)

/-- the unit +1 -/
abbrev one : num := (.pos, 1)

theorem fst_of_ne {s : sign} {a : ℝ} (h : a ≠ 0) : (of s a).1 = s := by simp [of, h]

theorem mul_of (s t : sign) (a b : ℝ) : mul (of s a) (of t b) = of (smul s t) (a * b) := by
  by_cases ha : a = 0
  · subst ha; simp [mul, of]
  by_cases hb : b = 0
  · subst hb; simp [mul, of]
  simp [mul, of, ha, hb]

theorem valid_mul {x y : num} (hx : valid x) (hy : valid y) : valid (mul x y) :=
  valid_of _ (mul_nonneg hx.1 hy.1)

@[simp] theorem zero_mul' (x : num) : mul zero x = zero := by simp [mul, of]

theorem mul_comm' (x y : num) : mul x y = mul y x := by
  simp only [mul, smul_comm x.1, mul_comm x.2]

theorem mul_assoc' {x y z : num} (hx : valid x) (hy : valid y) (hz : valid z) :
    mul (mul x y) z = mul x (mul y z) := by
  rw [← eq_of_valid hx, ← eq_of_valid hy, ← eq_of_valid hz]
  simp only [mul_of, smul_assoc, mul_assoc]

theorem one_mul' {x : num} (hx : valid x) : mul one x = x := by
  rw [← eq_of_valid hx, show one = of .pos 1 by simp [of], mul_of, smul_pos, one_mul]

theorem mul_one' {x : num} (hx : valid x) : mul x one = x := by
  rw [mul_comm', one_mul' hx]

/-- **the product distributes over ⊙** -/
theorem mul_comb {x y z : num} (hx : valid x) (hy : valid y) (hz : valid z) :
    mul x (y ⊙ z) = mul x y ⊙ mul x z := by
  rw [← eq_of_valid hx, ← eq_of_valid hy, ← eq_of_valid hz]
  obtain ⟨r, c⟩ := x; obtain ⟨s, a⟩ := y; obtain ⟨t, b⟩ := z
  have hc : 0 ≤ c := hx.1; have ha : 0 ≤ a := hy.1; have hb : 0 ≤ b := hz.1
  simp only
  rcases hc.eq_or_lt with h0 | hc'
  · subst h0
    simp only [of_zero, zero_mul', zero_comb valid_zero]
  rw [comb_of _ _ ha hb, mul_of, mul_of, comb_of _ _ (by positivity) (by positivity)]
  have key : c * b ≤ c * a ↔ b ≤ a := mul_le_mul_iff_of_pos_left hc'
  simp only [smul_inj]
  split_ifs <;> rw [mul_of] <;> first | (congr 1; ring) | (exfalso; tauto)

/-! ### reciprocals -/

/-- the reciprocal: inverse sign, inverse size (`recip zero = zero`) -/
noncomputable def recip (x : num) : num := of (sinv x.1) x.2⁻¹

theorem valid_recip {x : num} (hx : valid x) : valid (recip x) :=
  valid_of _ (inv_nonneg.2 hx.1)

theorem recip_of (s : sign) {a : ℝ} (ha : a ≠ 0) : recip (of s a) = of (sinv s) a⁻¹ := by
  simp [recip, of, ha]

/-- **x · (1/x) = 1** -/
theorem mul_recip {x : num} (hx : valid x) (h : x ≠ zero) : mul x (recip x) = one := by
  have ha : x.2 ≠ 0 := fun h2 => h (by rw [← eq_of_valid hx, h2, of_zero])
  rw [← eq_of_valid hx, recip_of _ ha, mul_of, smul_sinv, mul_inv_cancel₀ ha]
  simp [of]

/-- **the reciprocal is unique** -/
theorem recip_unique {x y : num} (hx : valid x) (hy : valid y) (h : mul x y = one) :
    y = recip x := by
  have hx0 : x ≠ zero := by
    rintro rfl; rw [← eq_of_valid hy, show zero = of .pos 0 by simp, mul_of, zero_mul] at h
    simp at h
  have := congrArg (mul (recip x)) h
  rw [← mul_assoc' (valid_recip hx) hx hy, mul_comm' (recip x), mul_recip hx hx0,
    one_mul' hy, mul_one' (valid_recip hx)] at this
  exact this

theorem recip_recip {x : num} (hx : valid x) : recip (recip x) = x := by
  by_cases h : x = zero
  · subst h; simp [recip, of]
  have ha : x.2 ≠ 0 := fun h2 => h (by rw [← eq_of_valid hx, h2, of_zero])
  rw [← eq_of_valid hx, recip_of _ ha, recip_of _ (inv_ne_zero ha), inv_inv]
  congr 1; cases x.1 <;> rfl

theorem recip_mul {x y : num} (hx : valid x) (hy : valid y) :
    recip (mul x y) = mul (recip x) (recip y) := by
  rw [← eq_of_valid hx, ← eq_of_valid hy, mul_of]
  obtain ⟨s, a⟩ := x; obtain ⟨t, b⟩ := y
  simp only
  by_cases ha : a = 0
  · subst ha; simp [recip, mul, of]
  by_cases hb : b = 0
  · subst hb; simp [recip, mul, of]
  rw [recip_of _ (mul_ne_zero ha hb), recip_of _ ha, recip_of _ hb, mul_of, mul_inv]
  congr 1; cases s <;> cases t <;> rfl

example : recip (of .plec 2) = of .neg (1 / 2) := by rw [recip_of _ two_ne_zero]; norm_num; rfl
example : recip (of .neg 2) = of .plec (1 / 2) := by rw [recip_of _ two_ne_zero]; norm_num; rfl

/-- the reciprocal does not respect ⊙ (1/(+1 ⊙ |1) is 1/0) -/
example : recip (of .pos 2 ⊙ of .plec 1) ≠ recip (of .pos 2) ⊙ recip (of .plec 1) := by
  rw [comb_of _ _ (by norm_num) (by norm_num), recip_of _ two_ne_zero, recip_of _ one_ne_zero,
    comb_of _ _ (by norm_num) (by norm_num)]
  simp (config := {decide := true}) [sinv, recip, of]
  norm_num

/-! ### fractions -/

/-- `x / y` is `x · (1/y)` -/
noncomputable def dv (x y : num) : num := mul x (recip y)

theorem dv_of (s t : sign) (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    dv (of s a) (of t b) = of (smul s (sinv t)) (a / b) := by
  rw [dv, recip_of _ hb, mul_of, div_eq_mul_inv]

/-- the sign rule for fractions: `|3 / −2 = −(3/2)` -/
example : dv (of .plec 3) (of .neg 2) = of .neg (3 / 2) := by
  rw [dv_of _ _ _ two_ne_zero]; rfl

/-- dividing undoes multiplying -/
theorem dv_mul {x y : num} (hx : valid x) (hy : valid y) (h : y ≠ zero) :
    mul (dv x y) y = x := by
  rw [dv, mul_assoc' hx (valid_recip hy) hy, mul_comm' (recip y), mul_recip hy h, mul_one' hx]

/-- **fractions add the school way**: `a/b ⊙ c/d = (ad ⊙ bc)/(bd)` -/
theorem frac_add {a b c d : num} (ha : valid a) (hb : valid b) (hc : valid c) (hd : valid d)
    (hb0 : b ≠ zero) (hd0 : d ≠ zero) :
    dv a b ⊙ dv c d = dv (mul a d ⊙ mul b c) (mul b d) := by
  have rb := valid_recip hb; have rd := valid_recip hd
  have hb2 : b.2 ≠ 0 := fun h => hb0 (by rw [← eq_of_valid hb, h, of_zero])
  have hd2 : d.2 ≠ 0 := fun h => hd0 (by rw [← eq_of_valid hd, h, of_zero])
  simp only [dv]
  rw [recip_mul hb hd, mul_comm' (mul a d ⊙ mul b c),
    mul_comb (valid_mul rb rd) (valid_mul ha hd) (valid_mul hb hc)]
  rw [← eq_of_valid ha, ← eq_of_valid hb, ← eq_of_valid hc, ← eq_of_valid hd]
  simp only [recip_of _ hb2, recip_of _ hd2, mul_of]
  congr 1
  · congr 1
    · generalize a.1 = s; generalize b.1 = t; generalize d.1 = u
      revert s t u; decide
    · field_simp
  · congr 1
    · generalize c.1 = s; generalize b.1 = t; generalize d.1 = u
      revert s t u; decide
    · field_simp

/-- **two fractions are equal exactly when the cross products are** -/
theorem frac_eq {a b c d : num} (ha : valid a) (hb : valid b) (hc : valid c) (hd : valid d)
    (hb0 : b ≠ zero) (hd0 : d ≠ zero) :
    dv a b = dv c d ↔ mul a d = mul b c := by
  have hb2 : b.2 ≠ 0 := fun h => hb0 (by rw [← eq_of_valid hb, h, of_zero])
  have hd2 : d.2 ≠ 0 := fun h => hd0 (by rw [← eq_of_valid hd, h, of_zero])
  rw [← eq_of_valid ha, ← eq_of_valid hb, ← eq_of_valid hc, ← eq_of_valid hd,
    dv_of _ _ _ hb2, dv_of _ _ _ hd2, mul_of, mul_of, of_eq_of, of_eq_of, div_eq_div_iff hb2 hd2,
    div_eq_zero_iff, mul_eq_zero]
  have hsign : smul a.1 (sinv b.1) = smul c.1 (sinv d.1) ↔ smul a.1 d.1 = smul b.1 c.1 := by
    generalize a.1 = s; generalize b.1 = t; generalize c.1 = u; generalize d.1 = v
    revert s t u v; decide
  rw [hsign]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rcases h2 with (h2 | h2) | h2
    · exact Or.inl (Or.inl h2)
    · exact absurd h2 hb2
    · exact Or.inr h2
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rcases h2 with (h2 | h2) | h2
    · exact Or.inl (Or.inl h2)
    · exact absurd h2 hd2
    · exact Or.inr h2

/-! ### whole powers -/

/-- the sign of a power: `n` steps of a third of a turn -/
def spow (s : sign) : ℕ → sign
  | 0 => .pos
  | n + 1 => smul (spow s n) s

theorem spow_three (s : sign) : spow s 3 = .pos := by cases s <;> rfl

theorem spow_add (s : sign) (m n : ℕ) : spow s (m + n) = smul (spow s m) (spow s n) := by
  induction n with
  | zero => simp [spow, smul_comm, smul_pos]
  | succ n ih => rw [← add_assoc, spow, spow, ih, smul_assoc]

theorem spow_mod (s : sign) (n : ℕ) : spow s n = spow s (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [spow_add]
  have : ∀ k, spow s (3 * k) = .pos := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, spow_add, ih, spow_three]; rfl
  rw [this, smul_pos]

/-- whole powers -/
noncomputable def npow (x : num) : ℕ → num
  | 0 => one
  | n + 1 => mul (npow x n) x

theorem pow_of (s : sign) (a : ℝ) (n : ℕ) : npow (of s a) n = of (spow s n) (a ^ n) := by
  induction n with
  | zero => simp [npow, spow, of]
  | succ n ih => rw [npow, ih, mul_of, spow, pow_succ]

theorem valid_npow {x : num} (hx : valid x) (n : ℕ) : valid (npow x n) := by
  rw [← eq_of_valid hx, pow_of]; exact valid_of _ (pow_nonneg hx.1 n)

/-- `(−2)² = |4`, `(|2)³ = +8` -/
example : npow (of .neg 2) 2 = of .plec 4 := by rw [pow_of]; norm_num; rfl
example : npow (of .plec 2) 3 = of .pos 8 := by rw [pow_of]; norm_num; rfl

/-! ### roots -/

/-- if 3 doesn't divide n, the n-th power map on signs is a bijection -/
theorem spow_inj {n : ℕ} (hn : ¬ 3 ∣ n) {s t : sign} (h : spow s n = spow t n) : s = t := by
  rw [spow_mod, spow_mod t] at h
  have : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h3 | h3 <;> rw [h3] at h <;> revert h <;> cases s <;> cases t <;> decide

/-- the sign of the n-th root of a number with sign `s` -/
def sroot (n : ℕ) (s : sign) : sign := if n % 3 = 1 then s else spow s 2

theorem spow_sroot {n : ℕ} (hn : ¬ 3 ∣ n) (s : sign) : spow (sroot n s) n = s := by
  rw [spow_mod, sroot]
  have : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h3 | h3 <;> simp only [h3] <;> cases s <;> rfl

/-- **if 3 doesn't divide n, n-th roots are unique** -/
theorem root_unique {n : ℕ} (hn : ¬ 3 ∣ n) {x y : num} (hx : valid x) (hy : valid y)
    (h : npow x n = npow y n) : x = y := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero 3)
  rw [← eq_of_valid hx, ← eq_of_valid hy] at h
  simp only [pow_of, of_eq_of] at h
  rw [← eq_of_valid hx, ← eq_of_valid hy, of_eq_of]
  obtain ⟨h1, h2⟩ := h
  have hab : x.2 = y.2 := (pow_left_inj₀ hx.1 hy.1 hn0).1 h1
  refine ⟨hab, ?_⟩
  rcases h2 with h2 | h2
  · left; exact pow_eq_zero_iff hn0 |>.1 h2
  · right; exact spow_inj hn h2

/-- **if 3 doesn't divide n, every number has an n-th root** -/
theorem root_exists {n : ℕ} (hn : ¬ 3 ∣ n) {y : num} (hy : valid y) :
    ∃ x, valid x ∧ npow x n = y := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero 3)
  refine ⟨of (sroot n y.1) (y.2 ^ (n⁻¹ : ℝ)), valid_of _ (Real.rpow_nonneg hy.1 _), ?_⟩
  rw [pow_of, spow_sroot hn, Real.rpow_inv_natCast_pow hy.1 hn0, eq_of_valid hy]

/-- every power by a multiple of 3 is positive -/
theorem spow_three_dvd {n : ℕ} (hn : 3 ∣ n) (s : sign) : spow s n = .pos := by
  rw [spow_mod, Nat.mod_eq_zero_of_dvd hn]; rfl

/-- **if 3 divides n, a positive number has exactly three n-th roots, one per ray** -/
theorem roots_three {n : ℕ} (hn : 3 ∣ n) (hn0 : n ≠ 0) {b : ℝ} (hb : 0 < b) {x : num}
    (hx : valid x) : npow x n = of .pos b ↔ ∃ s, x = of s (b ^ (n⁻¹ : ℝ)) := by
  have hr : 0 < b ^ (n⁻¹ : ℝ) := Real.rpow_pos_of_pos hb _
  constructor
  · intro h
    rw [← eq_of_valid hx, pow_of, spow_three_dvd hn, of_eq_of] at h
    refine ⟨x.1, ?_⟩
    conv_lhs => rw [← eq_of_valid hx]
    rw [of_eq_of]
    refine ⟨?_, Or.inr rfl⟩
    have := (pow_left_inj₀ hx.1 hr.le hn0).1 (by rw [h.1, Real.rpow_inv_natCast_pow hb.le hn0])
    exact this
  · rintro ⟨s, rfl⟩
    rw [pow_of, spow_three_dvd hn, Real.rpow_inv_natCast_pow hb.le hn0]

/-- **if 3 divides n, nothing off the + ray has an n-th root** -/
theorem no_root_off_pos {n : ℕ} (hn : 3 ∣ n) {s : sign} (hs : s ≠ .pos) {b : ℝ} (hb : 0 < b)
    (x : num) (hx : valid x) : npow x n ≠ of s b := by
  rw [← eq_of_valid hx, pow_of, spow_three_dvd hn, Ne, of_eq_of]
  rintro ⟨h1, h2 | h2⟩
  · exact hb.ne' (h1 ▸ h2)
  · exact hs h2.symm

/-- square roots need no new numbers: `√(−4) = |2`, and it's the only one -/
example (x : num) (hx : valid x) : npow x 2 = of .neg 4 ↔ x = of .plec 2 := by
  constructor
  · intro h
    refine root_unique (n := 2) (by norm_num) hx (valid_of _ (by norm_num)) ?_
    rw [h, pow_of]; norm_num; rfl
  · rintro rfl; rw [pow_of]; norm_num; rfl

/-! ### no rational powers of |1 -/

/-- **no exponent law for |^(p/q).** There's no way to give `|1` a power for every
    rational exponent so that powers add when exponents add and `|^1 = |`:
    `|^(1/3)` cubed would have to be `|`, and every cube is `+`. -/
theorem no_rational_powers :
    ¬ ∃ f : ℚ → sign, (∀ r q, f (r + q) = smul (f r) (f q)) ∧ f 1 = .plec := by
  rintro ⟨f, hf, h1⟩
  have h : (1 : ℚ) = 1 / 3 + (1 / 3 + 1 / 3) := by norm_num
  rw [h, hf, hf] at h1
  revert h1; generalize f (1 / 3) = s; cases s <;> decide

/-- with a denominator prime to 3 it does work: the sign of `s^(p/q)` is
    `s^(p·q)`, because `q² ≡ 1 (mod 3)`. Checked here as: raising that sign to
    the q-th power gives back `s^p`. -/
theorem rational_power_sign {p q : ℕ} (hq : ¬ 3 ∣ q) (s : sign) :
    spow (spow s (p * q)) q = spow s p := by
  have key : ∀ m n : ℕ, spow (spow s m) n = spow s (m * n) := by
    intro m n; induction n with
    | zero => rfl
    | succ n ih => rw [spow, ih, Nat.mul_succ, spow_add]
  rw [key, spow_mod, spow_mod s p]
  congr 1
  have : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases this with h | h <;> simp [Nat.mul_mod, h, Nat.mul_assoc]

end pleccative_real
