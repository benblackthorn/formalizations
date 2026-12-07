/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace Commons.Analysis.GaussianMeasure

open MeasureTheory

/-! # Derivative of the Gaussian weight -/

/-- The derivative of the standard Gaussian weight `x ↦ exp (-(x^2/2))`. -/
lemma deriv_gaussianWeight (x : ℝ) :
    deriv (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) x = -x * Real.exp (-(x ^ 2 / 2)) := by
  rw [deriv_exp (by simp)]
  simp [mul_comm]
  ring



end Commons.Analysis.GaussianMeasure
