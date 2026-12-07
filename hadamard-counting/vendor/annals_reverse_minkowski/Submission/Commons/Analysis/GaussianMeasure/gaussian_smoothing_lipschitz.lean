-- Modified for the Hadamard counting supplement to use direct proof imports.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Commons.Analysis.GaussianMeasure.mollified_infDist

@[expose] public section

open MeasureTheory Metric Filter Function Set
open scoped Topology ContDiff

namespace Commons.Analysis.GaussianMeasure

variable {m : ℕ}

/-! # Mass and integrability of the Gaussian kernel -/

/-- The total mass of the Gaussian kernel with variance `σ ^ 2` on `EuclideanSpace ℝ (Fin m)`. -/
lemma integral_exp_neg_norm_sq_div (σ : ℝ) (hσ : 0 < σ) :
    ∫ z : EuclideanSpace ℝ (Fin m), Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)) =
      (2 * Real.pi * σ ^ 2) ^ ((m : ℝ) / 2) := by
  have h1 := MollifierAux.integral_gauss (n := m) (σ / Real.sqrt 2) (by positivity)
  have e1 : 4 * (σ / Real.sqrt 2) ^ 2 = 2 * σ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have e2 : 4 * Real.pi * (σ / Real.sqrt 2) ^ 2 = 2 * Real.pi * σ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  simpa only [e1, e2] using h1

/-- Integrability of the Gaussian kernel with variance `σ ^ 2`. -/
lemma integrable_exp_neg_norm_sq_div (σ : ℝ) (hσ : 0 < σ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin m) => Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)))
      (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
  simpa using MollifierAux.integrable_one_add_pow_gauss (n := m) σ hσ 0




end Commons.Analysis.GaussianMeasure
