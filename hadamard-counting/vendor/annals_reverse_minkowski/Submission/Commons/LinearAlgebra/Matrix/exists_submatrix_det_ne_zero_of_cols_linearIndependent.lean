-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Commons.LinearAlgebra.Matrix.exists_det_ne_zero_of_rank_ge
public import Submission.Commons.LinearAlgebra.Matrix.linearIndependent_rat_of_int

@[expose] public section

open Matrix
open scoped BigOperators

namespace Commons.LinearAlgebra.Matrix

theorem exists_submatrix_det_ne_zero_of_cols_linearIndependent
    {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℤ)
    (h : LinearIndependent ℤ A.col) :
    ∃ e : Fin r ↪ Fin n, (A.submatrix e (fun j : Fin r => j)).det ≠ 0 := by
  classical
  -- work over ℚ
  let B : Matrix (Fin n) (Fin r) ℚ := A.map (fun z : ℤ => (z : ℚ))
  have hBcol : LinearIndependent ℚ B.col := by
    have hw := linearIndependent_rat_of_int A.col h
    change LinearIndependent ℚ (fun j : Fin r => fun i : Fin n => (B i j))
    simpa [B] using hw
  -- rank of `B` is `r`
  have hBrank : B.rank = r := by
    rw [B.rank_eq_finrank_span_cols]
    rw [finrank_span_eq_card hBcol]
    simp
  -- row space has dimension at least `r`
  have hrow : r ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range B.row)) := by
    rw [← B.rank_eq_finrank_span_row]
    rw [hBrank]
  -- pick `r` linearly independent rows
  obtain ⟨e, herow⟩ := exists_linearIndependent_comp_fin B.row hrow
  -- the square submatrix formed by these rows has linearly independent rows
  let Q : Matrix (Fin r) (Fin r) ℚ := B.submatrix e (fun j : Fin r => j)
  have hQrow : LinearIndependent ℚ Q.row := by
    have hfam : (B.submatrix e (fun j : Fin r => j)).row = B.row ∘ e := by
      ext i j
      simp [Matrix.row_apply]
    simpa [Q, hfam] using herow
  have hQunit : IsUnit Q := Matrix.linearIndependent_row_iff_isUnit.mp hQrow
  have hQdet : Q.det ≠ 0 := by
    have hu := (Matrix.isUnit_iff_isUnit_det Q).mp hQunit
    exact (isUnit_iff_ne_zero.mp hu)
  -- transfer back to the integer matrix
  refine ⟨e, ?_⟩
  let P : Matrix (Fin r) (Fin r) ℤ := A.submatrix e (fun j : Fin r => j)
  change P.det ≠ 0
  have hPQ : Q = P.map (fun z : ℤ => (z : ℚ)) := by
    simp [Q, P, B, Matrix.submatrix_map]
  have hPdetQ : ((P.det : ℤ) : ℚ) = Q.det := by
    rw [Int.cast_det]
    exact congrArg Matrix.det hPQ.symm
  intro hP0
  have hQ0 : Q.det = 0 := by
    rw [← hPdetQ]
    exact_mod_cast hP0
  exact hQdet hQ0

end Commons.LinearAlgebra.Matrix
