-- Modified for the Hadamard counting supplement to use direct proof imports.
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Commons.Analysis.GaussianMeasure.second_moment_diagonal
public import Submission.Commons.Analysis.GaussianMeasure.second_moment_offdiagonal

@[expose] public section

namespace Commons.Analysis.GaussianMeasure

/-- The full second-moment matrix of the standard Gaussian measure on
`EuclideanSpace ℝ (Fin n)` with density `x ↦ exp (-π‖x‖²)`: the `(i,j)` entry
`∫ x, xᵢ xⱼ exp (-π‖x‖²)` equals `1/(2π)` on the diagonal and `0` off it. -/
theorem gaussian_second_moment_matrix {n : ℕ} (i j : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n), (x i * x j) * Real.exp (-Real.pi * ‖x‖ ^ 2)
      = if i = j then 1 / (2 * Real.pi) else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    exact second_moment_diagonal i
  · rw [ite_eq_right hij]
    exact second_moment_offdiagonal hij

end Commons.Analysis.GaussianMeasure
