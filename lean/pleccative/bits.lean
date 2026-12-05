/-
  Storing pleccatives in bits.

  1. Why there's no "two's complement for pleccatives" (`no_twos_complement`).
     Two's complement works because n-bit wraparound addition is associative and
     ordinary addition maps into it. Any map from the arms into anything associative
     that respects addition, even only on sizes ≤ 1, has to send +2 and 0 to the same
     place. So no encoding can do pleccative addition with one associative instruction.

  2. The thirds encoding (M is called `cap` in the code). With M = (2ⁿ − 1)/3 (an integer whenever n is even, so
     for 8, 16, 32, 64, 128 bits), split the codes into zero and three equal blocks:

        0            → 0
        1 .. M       → +1 .. +M
        M+1 .. 2M    → |1 .. |M
        2M+1 .. 3M   → −1 .. −M

     For 8 bits, M = 0x55 and the blocks end at 0x55, 0xAA, 0xFF. Every code is used.
     Here we prove that encode/decode are inverse, and that the fast code-level
     formulas used in the C library compute ⊙, multiplication by |1, and so on.

  3. Division with remainder, ray by ray.
-/
import pleccative.questions

set_option linter.unusedSimpArgs false

namespace pleccative
open arms

/-! ### 1. no two's complement trick -/

/-- **No associative encoding.** If f respects ⊙ on numbers of size ≤ 1 (into any
    monoid), then f(+2) = f(0). So f can't be one-to-one. -/
theorem no_twos_complement {α : Type} (mo : mon α) (f : arms → α)
    (hf : ∀ x y, x.mag ≤ 1 → y.mag ≤ 1 → f (x ⊙ y) = mo.mul (f x) (f y))
    (h0 : f zero = mo.one) : f (plus 2) = f zero := by
  have pn : mo.mul (f (plus 1)) (f (minus 1)) = mo.one := by
    rw [← hf _ _ (by decide) (by decide), ← h0]; rfl
  have pq : mo.mul (f (plus 1)) (f (plec 1)) = mo.one := by
    rw [← hf _ _ (by decide) (by decide), ← h0]; rfl
  have qn : mo.mul (f (plec 1)) (f (minus 1)) = mo.one := by
    rw [← hf _ _ (by decide) (by decide), ← h0]; rfl
  -- u·w = 1 and w·v = 1 force u = v
  have uv : f (plus 1) = f (minus 1) := mo.inv_unique pq qn
  calc f (plus 2) = f (plus 1 ⊙ plus 1) := rfl
    _ = mo.mul (f (plus 1)) (f (plus 1)) := hf _ _ (by decide) (by decide)
    _ = mo.mul (f (plus 1)) (f (minus 1)) := by rw [← uv]
    _ = f zero := by rw [pn, h0]

/-- in particular, ordinary n-bit wraparound addition (or xor, or anything
    associative) can't be the addition circuit for pleccatives -/
theorem no_wraparound_code (n : Nat) (enc : arms → Nat)
    (hadd : ∀ x y, x.mag ≤ 1 → y.mag ≤ 1 → enc (x ⊙ y) = (enc x + enc y) % 2 ^ n)
    (h0 : enc zero = 0) (hlt : ∀ x, enc x < 2 ^ n) : enc (plus 2) = enc zero := by
  let mo : mon (Fin (2 ^ n)) :=
    { mul := fun a b => ⟨(a.val + b.val) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
      one := ⟨0, Nat.two_pow_pos n⟩
      mul_assoc := by
        intro a b c; apply Fin.ext
        show ((a.val + b.val) % 2 ^ n + c.val) % 2 ^ n = (a.val + (b.val + c.val) % 2 ^ n) % 2 ^ n
        rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
      one_mul := by intro a; apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
      mul_one := by intro a; apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt] }
  have := no_twos_complement mo (fun x => ⟨enc x, hlt x⟩)
    (by intro x y hx hy; apply Fin.ext; exact hadd x y hx hy)
    (by apply Fin.ext; exact h0)
  exact congrArg Fin.val this

/-! ### 2. the thirds encoding -/

namespace code

variable (cap : Nat)

/-- which block a nonzero code is in: 0 = +, 1 = |, 2 = − -/
def block (c : Nat) : Nat := if c ≤ cap then 0 else if c ≤ 2 * cap then 1 else 2

/-- size stored in a code -/
def size (c : Nat) : Nat := if c ≤ cap then c else if c ≤ 2 * cap then c - cap else c - 2 * cap

def sign_of : Nat → sign
  | 0 => .pos
  | 1 => .plec
  | _ => .neg

def decode (c : Nat) : arms := of (sign_of (block cap c)) (size cap c)

def block_of : sign → Nat
  | .pos => 0
  | .plec => 1
  | .neg => 2

def encode (x : arms) : Nat := if x.mag = 0 then 0 else block_of x.sgn * cap + x.mag

theorem decode_ifs (c : Nat) : decode cap c =
    if c = 0 then zero else if c ≤ cap then of .pos c
    else if c ≤ 2 * cap then of .plec (c - cap) else of .neg (c - 2 * cap) := by
  unfold decode block size
  by_cases h0 : c = 0
  · subst h0; simp [sign_of]
  · simp only [h0, if_false]
    by_cases h1 : c ≤ cap
    · simp [h1, sign_of]
    · by_cases h2 : c ≤ 2 * cap <;> simp [h1, h2, sign_of]

theorem region (c : Nat) (h : c ≤ 3 * cap) :
    c = 0 ∨ (0 < c ∧ c ≤ cap) ∨ (cap < c ∧ c ≤ 2 * cap) ∨ (2 * cap < c ∧ c ≤ 3 * cap) := by omega

theorem block_pos {c : Nat} (h : c ≤ cap) : block cap c = 0 := by
  unfold block; rw [if_pos h]
theorem block_plec {c : Nat} (h1 : cap < c) (h2 : c ≤ 2 * cap) : block cap c = 1 := by
  unfold block; rw [if_neg (by omega), if_pos h2]
theorem block_neg {c : Nat} (h1 : 2 * cap < c) : block cap c = 2 := by
  unfold block; rw [if_neg (by omega), if_neg (by omega)]
theorem size_pos {c : Nat} (h : c ≤ cap) : size cap c = c := by
  unfold size; rw [if_pos h]
theorem size_plec {c : Nat} (h1 : cap < c) (h2 : c ≤ 2 * cap) : size cap c = c - cap := by
  unfold size; rw [if_neg (by omega), if_pos h2]
theorem size_neg {c : Nat} (h1 : 2 * cap < c) : size cap c = c - 2 * cap := by
  unfold size; rw [if_neg (by omega), if_neg (by omega)]

@[simp] theorem decode_zero : decode cap 0 = zero := by simp [decode_ifs]

theorem decode_encode (x : arms) (h : x.mag ≤ cap) : decode cap (encode cap x) = x := by
  rw [← of_sgn_mag x] at h ⊢
  generalize x.sgn = s at *; generalize x.mag = m at *
  simp only [mag_of] at h
  by_cases hm : m = 0
  · subst hm; simp [encode, decode_ifs]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    simp only [encode, mag_of, hm, if_false, sgn_of hpos]
    rw [decode_ifs]
    cases s <;> simp only [block_of] <;> (repeat' split) <;>
      first | omega | (congr 1; omega)

theorem encode_decode (c : Nat) (h : c ≤ 3 * cap) : encode cap (decode cap c) = c := by
  rw [decode_ifs]
  rcases region cap c h with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h0; simp [encode]
  all_goals
    (repeat' split) <;> (try omega) <;>
    simp only [encode, mag_of] <;> (try rw [sgn_of (by omega)]) <;>
    simp only [block_of] <;> split <;> omega

/-- **The fast addition used in the C library.** Same block: add the other
    size onto the code. Different blocks: the bigger one loses the smaller size,
    straight off its code. Tie: 0. -/
def add (x y : Nat) : Nat :=
  if x = 0 then y else if y = 0 then x
  else if block cap x = block cap y then x + size cap y
  else if size cap y < size cap x then x - size cap y
  else if size cap x < size cap y then y - size cap x
  else 0

theorem add_spec (x y : Nat) (hx : x ≤ 3 * cap) (hy : y ≤ 3 * cap)
    (hov : block cap x = block cap y → size cap x + size cap y ≤ cap) :
    decode cap (add cap x y) = decode cap x ⊙ decode cap y := by
  by_cases hx0 : x = 0
  · subst hx0; simp [add]
  by_cases hy0 : y = 0
  · subst hy0; simp [add, hx0]
  have rx := region cap x hx
  have ry := region cap y hy
  rcases rx with h | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> try omega
  all_goals rcases ry with h | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> try omega
  all_goals
    first
    | rw [block_pos cap a2] at hov
    | rw [block_plec cap a1 a2] at hov
    | rw [block_neg cap a1] at hov
  all_goals
    first
    | rw [block_pos cap b2] at hov
    | rw [block_plec cap b1 b2] at hov
    | rw [block_neg cap b1] at hov
  all_goals simp only [add, hx0, hy0, if_false]
  all_goals
    first
    | rw [block_pos cap a2, size_pos cap a2]
    | rw [block_plec cap a1 a2, size_plec cap a1 a2]
    | rw [block_neg cap a1, size_neg cap a1]
  all_goals
    first
    | rw [block_pos cap b2, size_pos cap b2]
    | rw [block_plec cap b1 b2, size_plec cap b1 b2]
    | rw [block_neg cap b1, size_neg cap b1]
  all_goals (try simp only [Nat.reduceEqDiff, if_true, if_false, reduceCtorEq])
  all_goals (try simp only [true_implies] at hov)
  all_goals (try rw [size_pos cap a2] at hov); all_goals (try rw [size_plec cap a1 a2] at hov)
  all_goals (try rw [size_neg cap a1] at hov)
  all_goals (try rw [size_pos cap b2] at hov); all_goals (try rw [size_plec cap b1 b2] at hov)
  all_goals (try rw [size_neg cap b1] at hov)
  all_goals rw [decode_ifs cap x, decode_ifs cap y]
  all_goals simp only [hx0, hy0, if_false]
  all_goals (repeat' split) <;> (try omega)
  all_goals rw [decode_ifs]
  all_goals simp only [comb_of, reduceCtorEq, if_true, if_false]
  all_goals (repeat' split) <;> (try omega) <;> (try simp [of_eq_of, of_eq_zero, zero_eq_of]) <;> omega

/-- the branchless form the C code actually uses: no zero special cases -/
def add_bl (x y : Nat) : Nat :=
  if block cap x = block cap y then x + size cap y
  else if size cap x = size cap y then 0
  else if size cap y ≤ size cap x then x - size cap y
  else y - size cap x

theorem code_cases (c : Nat) :
    (block cap c = 0 ∧ size cap c = c ∧ c ≤ cap) ∨
    (block cap c = 1 ∧ size cap c = c - cap ∧ cap < c ∧ c ≤ 2 * cap) ∨
    (block cap c = 2 ∧ size cap c = c - 2 * cap ∧ 2 * cap < c) := by
  by_cases h1 : c ≤ cap
  · exact Or.inl ⟨block_pos cap h1, size_pos cap h1, h1⟩
  · by_cases h2 : c ≤ 2 * cap
    · exact Or.inr (Or.inl ⟨block_plec cap (by omega) h2, size_plec cap (by omega) h2, by omega, h2⟩)
    · exact Or.inr (Or.inr ⟨block_neg cap (by omega), size_neg cap (by omega), by omega⟩)

theorem add_bl_eq (x y : Nat) : add_bl cap x y = add cap x y := by
  unfold add_bl add
  rcases code_cases cap x with ⟨bx, sx, hx⟩ | ⟨bx, sx, hx⟩ | ⟨bx, sx, hx⟩ <;>
  rcases code_cases cap y with ⟨b_y, s_y, hy⟩ | ⟨b_y, s_y, hy⟩ | ⟨b_y, s_y, hy⟩ <;>
  rw [bx, sx, b_y, s_y] <;> (repeat' split) <;> omega

/-- multiplying by |1 rotates the blocks: + → | → − → + -/
def rot (c : Nat) : Nat := if c = 0 then 0 else if c ≤ 2 * cap then c + cap else c - 2 * cap

theorem mul_plec1_of (s : sign) (m : Nat) : arms.mul (plec 1) (of s m) = of (sign.plec * s) m := by
  cases m with
  | zero => rfl
  | succ k => simp [arms.mul, sgn_of (Nat.succ_pos k)]; rfl

theorem rot_spec (c : Nat) (hc : c ≤ 3 * cap) :
    decode cap (rot cap c) = arms.mul (plec 1) (decode cap c) := by
  rcases region cap c hc with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h0; simp [rot, arms.mul]
  all_goals rw [decode_ifs cap c]
  all_goals simp only [rot]
  all_goals (repeat' split) <;> (try omega)
  all_goals rw [decode_ifs, mul_plec1_of]
  all_goals (repeat' split) <;> (try omega)
  all_goals first | rfl | (congr 1; omega)

/-- a code in block b with size p decodes to the obvious thing -/
theorem decode_block (b p : Nat) (hb : b < 3) (hp : 0 < p) (hpM : p ≤ cap) :
    decode cap (b * cap + p) = of (sign_of b) p := by
  rw [decode_ifs]
  have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases this with rfl | rfl | rfl <;> (try simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add]) <;>
    (repeat' split) <;> (try omega) <;> (try simp only [sign_of]) <;> congr 1 <;> omega

theorem sign_of_add (a b : Nat) (ha : a < 3) (hb : b < 3) :
    sign_of ((a + b) % 3) = sign_of a * sign_of b := by
  have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ‹a = 0 ∨ _› with rfl | rfl | rfl <;> rcases ‹b = 0 ∨ _› with rfl | rfl | rfl <;> rfl

theorem block_lt (c : Nat) : block cap c < 3 := by
  unfold block; split <;> (try split) <;> omega

theorem decode_nonzero (c : Nat) (hc : c ≤ 3 * cap) (h0 : c ≠ 0) :
    decode cap c = of (sign_of (block cap c)) (size cap c) ∧ 0 < size cap c ∧ size cap c ≤ cap := by
  refine ⟨rfl, ?_, ?_⟩ <;> unfold size <;> (repeat' split) <;> omega

/-- code-level multiplication: add the block numbers mod 3, multiply the sizes -/
def mulc (x y : Nat) : Nat :=
  if x = 0 ∨ y = 0 then 0 else ((block cap x + block cap y) % 3) * cap + size cap x * size cap y

theorem mul_of_of (s t : sign) (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    arms.mul (of s m) (of t n) = of (s * t) (m * n) := by
  simp [arms.mul, sgn_of hm, sgn_of hn]

theorem mulc_spec (x y : Nat) (hx : x ≤ 3 * cap) (hy : y ≤ 3 * cap)
    (hov : size cap x * size cap y ≤ cap) :
    decode cap (mulc cap x y) = arms.mul (decode cap x) (decode cap y) := by
  by_cases hx0 : x = 0
  · subst hx0; simp [mulc, arms.mul]
  by_cases hy0 : y = 0
  · subst hy0; simp [mulc, arms.mul]
  obtain ⟨ex, px, qx⟩ := decode_nonzero cap x hx hx0
  obtain ⟨ey, py, qy⟩ := decode_nonzero cap y hy hy0
  simp only [mulc, hx0, hy0, or_self, if_false]
  rw [decode_block cap _ _ (Nat.mod_lt _ (by decide)) (Nat.mul_pos px py) hov, ex, ey,
    mul_of_of _ _ _ _ px py, sign_of_add _ _ (block_lt cap x) (block_lt cap y)]

example : mulc 85 (encode 85 (minus 3)) (encode 85 (minus 4)) = encode 85 (plec 12) := by decide

/-- the magic constant: 3 divides 2ⁿ − 1 for even n, so the blocks fit exactly -/
theorem thirds_fit (k : Nat) : (4 ^ k - 1) % 3 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp : 0 < 4 ^ k := Nat.pow_pos (by decide)
    rw [h]; omega

example : (2 ^ 8 - 1) / 3 = 0x55 := by decide
example : (2 ^ 16 - 1) / 3 = 0x5555 := by decide
example : (2 ^ 32 - 1) / 3 = 0x55555555 := by decide
example : (2 ^ 64 - 1) / 3 = 0x5555555555555555 := by decide
example : (2 ^ 128 - 1) / 3 = 0x55555555555555555555555555555555 := by decide

-- spot checks at 8 bits (M = 0x55 = 85)
example : decode 85 0x03 = plus 3 := by decide
example : decode 85 0x58 = plec 3 := by decide
example : decode 85 0xAD = minus 3 := by decide
example : add 85 (encode 85 (plec 5)) (encode 85 (plus 4)) = encode 85 (plec 1) := by decide

end code

/-! ### 3. division with remainder -/

/-- sign inverse for the cyclic product: + ↦ +, | ↦ −, − ↦ | -/
def sign.inv : sign → sign
  | .pos => .pos
  | .plec => .neg
  | .neg => .plec

theorem sign.inv_mul_cancel (s t : sign) : s * sign.inv t * t = s := by
  cases s <;> cases t <;> rfl

/-- **Division algorithm.** For y ≠ 0: x = q·y + r with
    q = (sign x / sign y)·(|x| div |y|) and r = (sign x)·(|x| mod |y|).
    The remainder sits on x's own ray, so the final + is ordinary same-ray addition. -/
theorem div_mod (x y : arms) (_hy : 0 < y.mag) :
    arms.mul (of (x.sgn * sign.inv y.sgn) (x.mag / y.mag)) y ⊙ of x.sgn (x.mag % y.mag) = x := by
  conv => rhs; rw [← of_sgn_mag x]
  generalize x.sgn = s; generalize x.mag = a
  generalize hb : y.mag = b at _hy
  have hmul : arms.mul (of (s * sign.inv y.sgn) (a / b)) y = of s (a / b * b) := by
    by_cases hq : a / b = 0
    · simp [arms.mul, hq]
    · simp only [arms.mul, mag_of, sgn_of (Nat.pos_of_ne_zero hq), sign.inv_mul_cancel, hb]
  rw [hmul, of_add, Nat.div_add_mod']

end pleccative
