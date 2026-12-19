module

public import WalshRank

import WGateExamples
import WMatrixExamples
import WSolution

/-! # Examples for the law, agreement, distance and margin claims -/

public section
noncomputable section
open Classical

namespace WalshRank.Examples

/-- The point mass on the one-bit constant matrix gives rank at most two at zero error. -/
theorem law_applied : PRank (fun _ _ : Word 1 => 1) 2 0 := by
  let M : Unit → CM 1 := fun _ => Matrix.of fun _ _ => (1 : ℂ)
  refine WalshRank.Verified.law 1 2 (fun _ _ => 1) 0 Unit (MeasureTheory.Measure.dirac ()) M
    ⟨MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ ())⟩
    (fun _ => Gates.Examples.matrix_rank_le_two _) ?_ ?_
  · intro x y
    simp [M]
  · intro x y
    simp [M]

/-- The constant-one sign table on one bit satisfies the agreement-correlation identity. -/
theorem agreement_applied :
    hitRate (fun _ _ : Word 1 => 1) = (1 + corr (fun _ _ : Word 1 => 1)) / 2 :=
  WalshRank.Verified.agreement 1 (fun _ _ => 1) (constant_one_input 1).1

/-- Rescaling the one-bit Walsh matrix by one half changes every entry with
the stated squared error. -/
theorem nearby_applied :
    let B := ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • walshMatrix 1
    (∀ x y, B x y ≠ walshMatrix 1 x y) ∧
      energy (B - walshMatrix 1) = (1 / 2 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * 1) :=
  WalshRank.Verified.nearby 1 (1 / 2) (div_pos zero_lt_one zero_lt_two)

/-- The origin `(0, 0)` lies inside the unit quarter circle and gives a positive decay margin. -/
theorem margin_applied :
    0 < (1 - Real.sqrt (1 - (0 : ℝ) ^ 2) * 0 - 0 * Real.sqrt (1 - (0 : ℝ) ^ 2)) /
      (4 * Real.sqrt 2) :=
  WalshRank.Verified.margin 0 0 le_rfl le_rfl (by simp)

end WalshRank.Examples
