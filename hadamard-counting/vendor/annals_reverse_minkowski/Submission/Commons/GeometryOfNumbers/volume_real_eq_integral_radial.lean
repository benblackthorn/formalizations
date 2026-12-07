/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Submission.Commons.Analysis.MeasureTheory.polar_integral

/-! # A radial indicator integral -/

@[expose] public section

set_option linter.style.haveILetI false

noncomputable section
open Set Function MeasureTheory Metric
open scoped Classical ENNReal NNReal Pointwise

namespace Commons.GeometryOfNumbers


/-- The integral, with respect to the measure `volumeIoiPow m` on `(0, +∞)` (density `r ↦ r ^ m`),
of the indicator of `(0, ρ]` equals `ρ ^ (m + 1) / (m + 1)`. -/
theorem integral_volumeIoiPow_indicator_Iic
    (m : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∫ r : Set.Ioi (0 : ℝ), ((Set.Iic ρ).indicator (fun _ : ℝ => (1 : ℝ))) (r : ℝ)
        ∂(MeasureTheory.Measure.volumeIoiPow m)
      = ρ ^ (m + 1) / (m + 1) := by
  simp only [MeasureTheory.Measure.volumeIoiPow]
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun r : Set.Ioi (0:ℝ) => ENNReal.ofReal ((r:ℝ) ^ m))]
  · have hcongr : (fun r : Set.Ioi (0:ℝ) =>
        (ENNReal.ofReal ((r:ℝ) ^ m)).toReal • ((Set.Iic ρ).indicator (fun _ : ℝ => (1:ℝ))) (r:ℝ))
      = (fun r : Set.Ioi (0:ℝ) =>
        (r:ℝ) ^ m * ((Set.Iic ρ).indicator (fun _ : ℝ => (1:ℝ))) (r:ℝ)) := by
      funext r
      rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) m), smul_eq_mul]
    rw [hcongr, integral_subtype_comap (μ := MeasureTheory.volume) (s := Set.Ioi (0:ℝ))
          measurableSet_Ioi
          (f := fun s : ℝ => s ^ m * ((Set.Iic ρ).indicator (fun _ : ℝ => (1:ℝ))) s)]
    have hpt : ∀ x : ℝ, x ^ m * ((Set.Iic ρ).indicator (fun _ : ℝ => (1:ℝ))) x
        = ((Set.Iic ρ).indicator (fun x : ℝ => x ^ m)) x := by
      intro x
      by_cases hx : x ∈ Set.Iic ρ
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    simp_rw [hpt]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hρ, integral_pow]
    simp
  · fun_prop
  · filter_upwards with r
    exact ENNReal.ofReal_lt_top


end Commons.GeometryOfNumbers
