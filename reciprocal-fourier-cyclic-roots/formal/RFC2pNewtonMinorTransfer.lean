module

public import RFC2pNewtonDegree
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Pi

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton

open scoped BigOperators

variable {R α β γ : Type*} [CommRing R]

/-- Expand each selected row through the intermediate index. Keeping
all functions avoids any implicit choice of order on a selected subset. -/
theorem minor_expansion [Fintype β] (T : Matrix α β R) (B : Matrix β γ R)
    {d : ℕ} (r : Fin d → α) (c : Fin d → γ) :
    ((T * B).submatrix r c).det =
      ∑ g : Fin d → β, (∏ i, T (r i) (g i)) * (B.submatrix g c).det := by
  classical
  rw [← Matrix.det_transpose ((T * B).submatrix r c), Matrix.det_apply']
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Matrix.det_transpose (B.submatrix g c), Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Finset.prod_mul_distrib]
  exact mul_left_comm _ _ _

theorem repeated_zero (B : Matrix β γ R) {d : ℕ}
    (g : Fin d → β) (c : Fin d → γ) (h : ¬ Function.Injective g) :
    (B.submatrix g c).det = 0 := by
  by_contra hn
  apply h
  intro i j hij
  by_contra hne
  apply hn
  apply Matrix.det_zero_of_row_eq hne
  funext k
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hij]

end Legendre.Kary.Signed.C2pNewton
