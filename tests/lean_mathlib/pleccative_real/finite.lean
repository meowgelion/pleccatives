/-
  Two finite pleccative hyperfields, checked by the kernel.

  * F₄, the 4-element field: 0 and the three signs, s + s = 0, two different
    signs add to the third. It's K with all sizes forgotten. −1 = 1 here.
  * V, the 7-element sign hyperfield: 0 and six signs ±w^j. A sum of two
    different-angle signs can be either one; opposite signs can be anything.
    −1 is a genuine fourth sign here, so there are six.
-/
import pleccative_real.algebra
import pleccative_real.signs

namespace pleccative_real
open pleccative (sign)

/-! ### F₄ -/

def f4_field : plec_hyperfield f4 where
  zero := .o
  one := .e .pos
  add x y := {f4.add x y}
  mul := f4.mul
  neg x := x
  turn := .e .plec
  add_comm x y := by simp only [Set.singleton_eq_singleton_iff]; exact f4.add_comm x y
  add_assoc x y z t := by
    simp only [Set.mem_singleton_iff, exists_eq_left]
    rw [f4.add_assoc]
  zero_add x := by simp only [Set.singleton_eq_singleton_iff]; cases x <;> rfl
  neg_iff x y := by simp only [Set.mem_singleton_iff]; revert x y; decide
  reversible x y z := by simp only [Set.mem_singleton_iff]; revert x y z; decide
  mul_assoc x y z := by revert x y z; decide
  mul_comm x y := by revert x y; decide
  one_mul x := by revert x; decide
  zero_mul x := by cases x <;> rfl
  mul_inv x := by revert x; decide
  zero_ne_one := by decide
  distrib a x y t := by simp only [Set.mem_singleton_iff]; revert a x y t; decide
  turn_cube := by decide
  turn_ne_one := by decide

/-- in F₄ the honest −1 is 1 -/
example : f4_field.neg f4_field.one = f4_field.one := by decide

/-! ### V -/

/-- none is 0; some (n, j) is (−1)ⁿ·wʲ -/
abbrev v7 := Option (Bool × Fin 3)

def vmem (t x y : v7) : Bool :=
  match x, y with
  | none, _ => t == y
  | _, none => t == x
  | some (n, j), some (m, k) =>
      if j = k then (if n = m then t == x else true)
      else t == x || t == y

def vmul : v7 → v7 → v7
  | some (n, j), some (m, k) => some (xor n m, j + k)
  | _, _ => none

def vneg : v7 → v7
  | some (n, j) => some (!n, j)
  | none => none

def v_field : plec_hyperfield v7 where
  zero := none
  one := some (false, 0)
  add x y := {t | vmem t x y = true}
  mul := vmul
  neg := vneg
  turn := some (false, 1)
  add_comm x y := by
    ext t; simp only [Set.mem_setOf_eq]; revert t x y; decide
  add_assoc x y z t := by
    simp only [Set.mem_setOf_eq]; revert x y z t; decide
  zero_add x := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]; revert t x; decide
  neg_iff x y := by simp only [Set.mem_setOf_eq]; revert x y; decide
  reversible x y z := by simp only [Set.mem_setOf_eq]; revert x y z; decide
  mul_assoc x y z := by revert x y z; decide
  mul_comm x y := by revert x y; decide
  one_mul x := by revert x; decide
  zero_mul x := rfl
  mul_inv x := by revert x; decide
  zero_ne_one := by decide
  distrib a x y t := by simp only [Set.mem_setOf_eq]; revert a x y t; decide
  turn_cube := by decide
  turn_ne_one := by decide

/-- in V the honest −1 is new, and the general theorem gives six distinct signs -/
example : v_field.neg v_field.one ≠ v_field.one := by decide

example := v_field.six_signs (by decide)

end pleccative_real
