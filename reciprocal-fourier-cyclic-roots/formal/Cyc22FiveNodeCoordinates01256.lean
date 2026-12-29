module

public import Cyc22FiveNodeOneReplacementRatios

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open scoped BigOperators

section
variable {R : Type*} [CommRing R]

/-- Actual coordinate columns 0,1,2,5,6 in their original order. -/
def coordinates01256 (A B K L : R) : Matrix (Fin 5) (Fin 5) R :=
  fun i j =>
    if j = 3 then powerFive A B K L i
    else if j = 4 then powerSix A B K L i
    else if i = j then 1 else 0

/-- No reindexing or division: the last two actual power columns are
their degree-five and degree-six monic recurrence vectors. -/
theorem factor01256 (r : Fin 5 → R) (A B K L : R)
    (root : ∀ i, (r i)^5+A*(r i)^3-B*(r i)^2+K*(r i)-L = 0) :
    mono5 r ![0,1,2,5,6] = vand5 r * coordinates01256 A B K L := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  fin_cases j
  · simp [mono5, vand5, coordinates01256, mul_ite]
  · simp [mono5, vand5, coordinates01256, mul_ite]
  · simp [mono5, vand5, coordinates01256, mul_ite]
  · calc
      (mono5 r ![0,1,2,5,6]) i 3 = (r i)^5 := rfl
      _ = readCoordinates (r i) (powerFive A B K L) :=
        coord5 (r i) A B K L (root i)
      _ = _ := by
        simp only [readCoordinates, coordinates01256, vand5]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · calc
      (mono5 r ![0,1,2,5,6]) i 4 = (r i)^6 := rfl
      _ = readCoordinates (r i) (powerSix A B K L) :=
        coord6 (r i) A B K L (root i)
      _ = _ := by
        simp only [readCoordinates, coordinates01256,
          vand5]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The corner is [-A,B;0,-A]. The first three diagonal entries remain one. -/
theorem coordinates_det01256 (A B K L : R) :
    (coordinates01256 A B K L).det = A^2 := by
  have upper : (coordinates01256 A B K L).IsUpperTriangular := by
    intro i j hj
    fin_cases i <;> fin_cases j <;>
      simp_all [coordinates01256, powerFive, Fin.lt_def]
  rw [Matrix.det_of_isUpperTriangular upper]
  simp [Fin.prod_univ_succ, coordinates01256, powerFive, powerSix]; ring

theorem det01256 (r : Fin 5 → R) (A B K L : R)
    (root : ∀ i, (r i)^5+A*(r i)^3-B*(r i)^2+K*(r i)-L = 0) :
    (mono5 r ![0,1,2,5,6]).det = (vand5 r).det * A^2 := by
  rw [factor01256 r A B K L root, Matrix.det_mul, coordinates_det01256]

end

end RF.CyclicRootRoles.At22.ZeroRepeat
