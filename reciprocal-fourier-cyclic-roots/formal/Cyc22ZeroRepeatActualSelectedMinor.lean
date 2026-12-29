module

public import Cyc22ZeroRepeatLowDegreeGate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

public section

noncomputable section

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators

/-- Same ordered physical node list; the selected exponent addresses are
columns here, not positions in a replacement or permuted physical list. -/
@[expose] def selectedNodeMinor (z : Fin 5 → F) (e : Fin 5 ↪ Fin 9) :
    Matrix (Fin 5) (Fin 5) F :=
  fun i j => (z i)^(e j).val

/-- Product of reciprocal factorials of the selected exponents. -/
@[expose] def exponentFactorialWeight (e : Fin 5 ↪ Fin 9) : F :=
  ∏ i, ((e i).val.factorial : F)⁻¹

private def scalarRight (L : Fin 5 → F) (e : Fin 5 ↪ Fin 9) :
    Matrix (Fin 5) (Fin 5) F :=
  fun i j => (L j)^(e i).val * ((e i).val.factorial : F)⁻¹

theorem actual_left_minor_det (z : Fin 5 → F) (e : Fin 5 ↪ Fin 9) :
    ((rowPowers z).submatrix id e).det = C (selectedNodeMinor z e).det := by
  change ((selectedNodeMinor z e).map C).det = _
  exact (C.map_det (selectedNodeMinor z e)).symm

private theorem scalarRight_det (L : Fin 5 → F) (e : Fin 5 ↪ Fin 9) :
    (scalarRight L e).det =
      exponentFactorialWeight e * (selectedNodeMinor L e).det := by
  have h : scalarRight L e =
      Matrix.diagonal (fun i => ((e i).val.factorial : F)⁻¹) * (selectedNodeMinor L e)ᵀ := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul]
    change (L j)^(e i).val * ((e i).val.factorial : F)⁻¹ =
      ((e i).val.factorial : F)⁻¹ * (L j)^(e i).val
    exact mul_comm _ _
  rw [h,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_transpose]; rfl

/-- The right minor's T-grading and inverse-factorial determinant multiplier
are exact for the actual columnPowers owner and the same chosen exponent list. -/
theorem actual_right_minor_det (L : Fin 5 → F) (e : Fin 5 ↪ Fin 9) :
    ((columnPowers L).submatrix e id).det =
      X^(∑ i, (e i).val) * C (exponentFactorialWeight e * (selectedNodeMinor L e).det) := by
  have h : (columnPowers L).submatrix e id =
      Matrix.of fun i j => X^(e i).val * ((scalarRight L e).map C) i j := by
    apply Matrix.ext
    intro i j
    change C ((L j)^(e i).val * ((e i).val.factorial : F)⁻¹) * X^(e i).val =
      X^(e i).val * C ((L j)^(e i).val * ((e i).val.factorial : F)⁻¹)
    exact mul_comm _ _
  rw [h,row_grading_det,← scalarRight_det]
  exact congrArg (fun a : F[X] => X^(∑ i, (e i).val) * a) (C.map_det (scalarRight L e)).symm

/-- One exact paired factor after the sorted grouping, before any Schur
quotient, center shift, or common-factor removal. Transposing L adds no sign. -/
theorem actual_selected_minor_term (z L : Fin 5 → F) (e : Fin 5 ↪ Fin 9) :
    ((rowPowers z).submatrix id e).det * ((columnPowers L).submatrix e id).det =
      X^(∑ i, (e i).val) *
        C ((selectedNodeMinor z e).det *
          (exponentFactorialWeight e * (selectedNodeMinor L e).det)) := by
  rw [actual_left_minor_det,actual_right_minor_det,mul_left_comm]
  exact congrArg (fun a : F[X] => X^(∑ i, (e i).val) * a) (map_mul C _ _).symm

end RF.CyclicRootRoles.At22.ZeroRepeat

end

end
