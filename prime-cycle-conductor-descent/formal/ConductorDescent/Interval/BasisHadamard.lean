module

public import ConductorDescent.Interval.BasisNorm

/-!
# Two elementary determinant estimates

Expand the area identity for two vectors and use it again on the
cross product to bound the three-row determinant.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

theorem area (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M.det ^ 2 ≤ sizeSq (M 0) * sizeSq (M 1) := by
  rw [det_fin_two, sizeSq, sizeSq, Fin.sum_univ_two, Fin.sum_univ_two]
  apply le_of_sub_nonneg
  convert! sq_nonneg (M 0 0 * M 1 0 + M 0 1 * M 1 1) using 1
  ring

private abbrev Plane := Row (Fin 3)

private def inner (a b : Plane) := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

private def normal (a b : Plane) : Plane :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private theorem identity (a b : Plane) :
    sizeSq (normal a b) + inner a b ^ 2 = sizeSq a * sizeSq b := by
  simp [sizeSq, normal, inner, Fin.sum_univ_three]
  ring

theorem volume (M : Matrix (Fin 3) (Fin 3) ℤ) :
    M.det ^ 2 ≤ sizeSq (M 0) * sizeSq (M 1) * sizeSq (M 2) := by
  have eq : M.det = inner (normal (M 0) (M 1)) (M 2) := by
    simp [det_fin_three, inner, normal]
    ring
  rw [eq]
  refine le_trans (b := sizeSq (normal (M 0) (M 1)) * sizeSq (M 2)) ?_
    (mul_le_mul_of_nonneg_right ?_ (nonnegative _))
  · rw [← identity]
    exact le_add_of_nonneg_left (nonnegative _)
  rw [← identity]
  exact le_add_of_nonneg_right (sq_nonneg _)

end ConductorDescent.Interval.Basis
