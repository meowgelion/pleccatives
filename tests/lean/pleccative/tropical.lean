/-
  tropical stuff

  * the arms is the (min-)tropical line: in ℤ³ modulo (1,1,1), the points where
    the smallest coordinate shows up at least twice are exactly the classes of
    k·e_i with k ≥ 0, i.e. +k, |k, −k (`tline_iff`)
  * a pile (L, M, S), sorted biggest first, sits at Hilbert distance M − S from
    the arms, and Balance is a nearest point (`hilbert_to_arms`)
  * "tropical pleccatives": the bigger size just wins, and an exact tie between
    different rays leaves the two tied numbers or anything smaller on any ray.
    this hyperaddition is associative. here the kernel checks it for every
    triple with sizes ≤ 3 (scripts check up to 7, docs have the general argument)
-/
import pleccative.circulant

namespace pleccative

/-! ### the tropical line -/

def min3 (x y z : Int) : Int := min x (min y z)

/-- smallest coordinate attained at least twice -/
def on_tline (x y z : Int) : Prop :=
  (x = min3 x y z ∧ y = min3 x y z) ∨ (x = min3 x y z ∧ z = min3 x y z) ∨
  (y = min3 x y z ∧ z = min3 x y z)

theorem tline_iff (x y z : Int) :
    on_tline x y z ↔ ∃ t k : Int, 0 ≤ k ∧
      ((x = t + k ∧ y = t ∧ z = t) ∨ (x = t ∧ y = t + k ∧ z = t) ∨ (x = t ∧ y = t ∧ z = t + k)) := by
  unfold on_tline min3
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x, z - x, by omega, Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)⟩
    · exact ⟨x, y - x, by omega, Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)⟩
    · exact ⟨y, x - y, by omega, Or.inl ⟨by omega, rfl, by omega⟩⟩
  · rintro ⟨t, k, hk, h | h | h⟩ <;> omega

/-! ### distance from a pile to the arms -/

def hilbert (x y z x' y' z' : Int) : Int :=
  max (x - x') (max (y - y') (z - z')) - min (x - x') (min (y - y') (z - z'))

/-- with totals l ≥ m ≥ s (on rays 0, 1, 2): every arms point k·e_i is at
    Hilbert distance ≥ m − s, and Balance (l − m)·e_0 is exactly that far -/
theorem hilbert_to_arms (l m s : Int) (h1 : m ≤ l) (h2 : s ≤ m) :
    hilbert l m s (l - m) 0 0 = m - s ∧
    ∀ k : Int, 0 ≤ k →
      m - s ≤ hilbert l m s k 0 0 ∧ m - s ≤ hilbert l m s 0 k 0 ∧ m - s ≤ hilbert l m s 0 0 k := by
  unfold hilbert
  refine ⟨by omega, fun k hk => ⟨by omega, by omega, by omega⟩⟩

/-! ### tropical pleccatives -/

/-- w ∈ x ⊞ y, tropical version -/
def tmem (w x y : arms) : Bool :=
  if y.mag < x.mag then w = x
  else if x.mag < y.mag then w = y
  else if x.mag = 0 ∨ x.sgn = y.sgn then w = x
  else w = x || w = y || decide (w.mag < x.mag)

/-- all numbers with size ≤ k -/
def upto (k : Nat) : List arms :=
  arms.zero :: (List.range k).flatMap (fun j => [arms.ray .pos j, arms.ray .plec j, arms.ray .neg j])

/-- membership in (x ⊞ y) ⊞ z vs x ⊞ (y ⊞ z), searching the middle term in `upto k` -/
def left (k : Nat) (w x y z : arms) : Bool := (upto k).any (fun v => tmem v x y && tmem w v z)
def right (k : Nat) (w x y z : arms) : Bool := (upto k).any (fun v => tmem v y z && tmem w x v)

/-- the kernel checks every triple (and every possible answer) with sizes ≤ 2 -/
theorem tropical_assoc_upto2 :
    (upto 2).all (fun x => (upto 2).all (fun y => (upto 2).all (fun z =>
      (upto 2).all (fun w => left 2 w x y z == right 2 w x y z)))) = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- same thing for sizes ≤ 3 (about half a minute) -/
theorem tropical_assoc_upto3 :
    (upto 3).all (fun x => (upto 3).all (fun y => (upto 3).all (fun z =>
      (upto 3).all (fun w => left 3 w x y z == right 3 w x y z)))) = true := by
  decide

/-- and the naive version (leftovers only on the two tied rays) really isn't associative -/
def tmem_naive (w x y : arms) : Bool :=
  if y.mag < x.mag then w = x
  else if x.mag < y.mag then w = y
  else if x.mag = 0 ∨ x.sgn = y.sgn then w = x
  else w = x || w = y || (decide (w.mag < x.mag) && (w.mag = 0 || w.sgn = x.sgn || w.sgn = y.sgn))

example :
    ((upto 2).any (fun v => tmem_naive v (arms.plec 2) (arms.minus 2) && tmem_naive (arms.plus 1) v (arms.plus 1))) ≠
    ((upto 2).any (fun v => tmem_naive v (arms.minus 2) (arms.plus 1) && tmem_naive (arms.plus 1) (arms.plec 2) v)) := by
  decide

end pleccative
