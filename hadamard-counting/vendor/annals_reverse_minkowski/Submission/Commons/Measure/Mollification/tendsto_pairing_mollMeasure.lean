/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # Mollification as convolution with a normalized bump -/

@[expose] public section

namespace Commons.Measure.Mollification

open MeasureTheory Metric Set Filter Function ContinuousLinearMap
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace Convolution

/-- The mollification of `ψ` by the normed bump `k`, written as an integral over the first
variable, is the convolution of `k.normed volume` with `ψ`. -/
lemma mollify_eq_convolution {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (t : EuclideanSpace ℝ (Fin n)) :
    (∫ z, ψ z * (k.normed volume) (z - t))
      = (k.normed volume ⋆[lsmul ℝ ℝ, volume] ψ) t := by
  rw [convolution_lsmul_swap]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z
  rw [← neg_sub z t, ContDiffBump.normed_neg]
  rw [smul_eq_mul, mul_comm]



end Commons.Measure.Mollification
