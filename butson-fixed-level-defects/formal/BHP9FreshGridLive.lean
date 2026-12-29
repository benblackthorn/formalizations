module

public import BHP9FreshGridCells
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin

public section

namespace BHP9.Fresh.Grid
open BHP9.Packing.Place13 (F Valid residue)

private theorem cast_mod (a b : ℤ) (h : a%13 = b%13) : (a : F) = (b : F) :=
  (ZMod.intCast_eq_intCast_iff a b 13).mpr h

private theorem unit_den (j : N) : (den j : F) ≠ 0 := by
  intro h
  have e : (den j : F) = ((0:ℤ) : F) := by simpa only [Int.cast_zero] using h
  have he : den j % 13 = (0:ℤ) % 13 :=
    (ZMod.intCast_eq_intCast_iff (den j) 0 13).mp e
  exact (den_ok j).2 (by simpa using he)

theorem valid : Valid grid := by
  rintro ⟨_,j⟩
  exact ⟨(den_ok j).1,unit_den j⟩

theorem residue_at (i j : N) : residue grid i j = (reduced i j : F) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  change BHP9.Packing.Place13.modPlace ⟨(num i j).re, (num i j).im⟩ /
    (den j : F) = (reduced i j : F)
  rw [BHP9.Packing.Place13.mod_value]
  apply (div_eq_iff (unit_den j)).mpr
  have h := cast_mod ((num i j).re + (num i j).im * 9) (reduced i j * den j)
    (cell_ok i j)
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h

private theorem fold15_sum (f : N → ℤ) : fold15 f = ∑ k, f k := by
  simp [fold15, N, Fin.sum_univ_succ]

/-- Right-inverse coefficients read as a matrix over the residue field. -/
def right : Matrix N N F := Matrix.of fun i j => (inverse i j : F)

theorem checked_right : residue grid * right = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := cast_mod (dot i j) (if i = j then 1 else 0) (dual_ok i j)
  unfold dot at h
  rw [fold15_sum] at h
  by_cases he : i = j <;>
    simpa only [residue_at, right, Matrix.of_apply, Int.cast_sum, Int.cast_mul,
      he, ite_true, ite_false, Int.cast_one, Int.cast_zero] using h

theorem live : (residue grid).det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det checked_right
  rw [Matrix.det_mul, Matrix.det_one, hz, zero_mul] at h
  exact (by decide : (0 : F) ≠ 1) h

end BHP9.Fresh.Grid
