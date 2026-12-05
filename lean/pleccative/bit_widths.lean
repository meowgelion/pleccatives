/-
  which numbers of signs fit which word sizes

  n rays fit a b-bit word with nothing wasted exactly when n divides 2^b − 1,
  i.e. when the multiplicative order of 2 mod n divides b. the key fact is that
  2^b mod n only depends on b mod (the order) (`pow_mod_period`). from it:

    3 signs:  fit ⟺ b even                 (order of 2 mod 3 is 2)
    5 signs:  fit ⟺ 4 ∣ b                  (order 4)
    7 signs:  fit ⟺ 3 ∣ b                  (order 3), so never 8/16/32/64/128
    15 signs: fit ⟺ 4 ∣ b
    17 signs: fit ⟺ 8 ∣ b
    2 signs:  never (2^b − 1 is odd)
-/
import pleccative.order_and_n_signs

namespace pleccative

/-- if 2^k ≡ 1 (mod n) then 2^b mod n only depends on b mod k -/
theorem pow_mod_period (n k b : Nat) (hn : 1 < n) (hk : 2 ^ k % n = 1) :
    2 ^ b % n = 2 ^ (b % k) % n := by
  have hb : b = k * (b / k) + b % k := (Nat.div_add_mod b k).symm
  conv => lhs; rw [hb]
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, hk, Nat.one_pow,
    Nat.mod_eq_of_lt hn, Nat.one_mul, Nat.mod_mod]

/-- fitting means 2^b ≡ 1, and that only depends on b mod k -/
theorem fits_iff (n k b : Nat) (hn : 1 < n) (hk : 2 ^ k % n = 1) :
    (2 ^ b - 1) % n = 0 ↔ 2 ^ (b % k) % n = 1 := by
  rw [← pow_mod_period n k b hn hk]
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  generalize 2 ^ b = x at *
  constructor
  · intro h
    have e : x = (x - 1) + 1 := by omega
    rw [e, Nat.add_mod, h, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hn]
  · intro h
    have e := Nat.div_add_mod x n
    rw [h] at e
    rw [show x - 1 = n * (x / n) by omega, Nat.mul_mod_right]

theorem fits3 (b : Nat) : (2 ^ b - 1) % 3 = 0 ↔ b % 2 = 0 := by
  rw [fits_iff 3 2 b (by decide) (by decide)]
  have : b % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize b % 2 = r at *
  revert r; decide

theorem fits5 (b : Nat) : (2 ^ b - 1) % 5 = 0 ↔ b % 4 = 0 := by
  rw [fits_iff 5 4 b (by decide) (by decide)]
  have : b % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize b % 4 = r at *
  revert r; decide

theorem fits7 (b : Nat) : (2 ^ b - 1) % 7 = 0 ↔ b % 3 = 0 := by
  rw [fits_iff 7 3 b (by decide) (by decide)]
  have : b % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize b % 3 = r at *
  revert r; decide

theorem fits15 (b : Nat) : (2 ^ b - 1) % 15 = 0 ↔ b % 4 = 0 := by
  rw [fits_iff 15 4 b (by decide) (by decide)]
  have : b % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize b % 4 = r at *
  revert r; decide

theorem fits17 (b : Nat) : (2 ^ b - 1) % 17 = 0 ↔ b % 8 = 0 := by
  rw [fits_iff 17 8 b (by decide) (by decide)]
  have : b % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize b % 8 = r at *
  revert r; decide

/-- so 7 signs never fit a power-of-two width (8, 16, …), since none is a multiple of 3 -/
example : ∀ j, (2 ^ (2 ^ (j + 3)) - 1) % 7 ≠ 0 := by
  intro j
  rw [Ne, fits7]
  have : 2 ^ (j + 3) % 3 ≠ 0 := by
    rw [pow_mod_period 3 2 (j + 3) (by decide) (by decide)]
    have : (j + 3) % 2 < 2 := Nat.mod_lt _ (by decide)
    generalize (j + 3) % 2 = r at *
    revert r; decide
  exact this

end pleccative
