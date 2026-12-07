/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Weighted Hölder inequality for the extended nonnegative integral -/

@[expose] public section

namespace Commons.Measure.Integral

open MeasureTheory
open scoped ENNReal

section Helpers






/-- Weighted Hölder inequality in `ℝ≥0∞`: for `q ≥ 1`,
`(∫ f g)^q ≤ (∫ f^q g) * (∫ g)^(q-1)`. -/
lemma lintegral_mul_pow_le {α} [MeasurableSpace α] {ν : Measure α} {q : ℝ} (hq : 1 ≤ q)
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    (∫⁻ u, f u * g u ∂ν) ^ q ≤ (∫⁻ u, f u ^ q * g u ∂ν) * (∫⁻ u, g u ∂ν) ^ (q - 1) := by
  rcases eq_or_lt_of_le hq with h1 | hq1
  · subst h1
    simp
  · have hq0 : 0 < q := by linarith
    have hp : 0 ≤ 1 / q := by positivity
    have hr : 0 ≤ (q - 1) / q := by positivity
    have hpq : 1 / q + (q - 1) / q = 1 := by field_simp; ring
    have hF : AEMeasurable (fun u => f u ^ q * g u) ν := (hf.pow_const q).mul hg
    have hHolder := ENNReal.lintegral_mul_norm_pow_le hF hg hp hr hpq
    have hreal : (fun u => (f u ^ q * g u) ^ (1 / q) * g u ^ ((q - 1) / q))
        = fun u => f u * g u := by
      funext u
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
      rw [← ENNReal.rpow_mul, show q * (1 / q) = 1 by field_simp, ENNReal.rpow_one]
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q) ((q - 1) / q) (by positivity) hr, hpq,
        ENNReal.rpow_one]
    rw [hreal] at hHolder
    have h2 := ENNReal.rpow_le_rpow hHolder hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ q)] at h2
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
    rw [show (1 / q) * q = 1 by field_simp, show ((q - 1) / q) * q = q - 1 by field_simp] at h2
    rw [ENNReal.rpow_one] at h2
    exact h2





end Helpers



end Commons.Measure.Integral
