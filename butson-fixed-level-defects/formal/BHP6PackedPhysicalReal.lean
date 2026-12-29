module

public import BHP6PackedPhysicalPencil
public import BHP6PackedRealGcd

public section

namespace BHP6.SignedBase

open Matrix
open BHP6.MarkedTraceInput

theorem physical_no_common_real_zero (t : ℝ) :
    ¬ (((physicalAt t).submatrix (rmap .first) (cmap .first)).det = 0 ∧
       ((physicalAt t).submatrix (rmap .second) (cmap .second)).det = 0) := by
  rintro ⟨h₁,h₂⟩
  apply packed_no_common_real_zero t
  constructor
  · rw [cleared_determinant, h₁, mul_zero]
  · rw [cleared_determinant, h₂, mul_zero]

theorem lower_of_mark (A : Matrix (Fin 30) (Fin 25) ℝ) (m : Mark)
    (h : (A.submatrix (rmap m) (cmap m)).det ≠ 0) : 21 ≤ A.rank := by
  have b := Matrix.rank_submatrix_le A (rmap m) (cmap m)
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at b
  exact b

theorem physicalAt_rank (t : ℝ) : 21 ≤ (physicalAt t).rank := by
  classical
  by_cases h : ((physicalAt t).submatrix (rmap .first) (cmap .first)).det = 0
  · exact lower_of_mark (physicalAt t) .second
      (fun hs => physical_no_common_real_zero t ⟨h,hs⟩)
  · exact lower_of_mark (physicalAt t) .first h

end BHP6.SignedBase
