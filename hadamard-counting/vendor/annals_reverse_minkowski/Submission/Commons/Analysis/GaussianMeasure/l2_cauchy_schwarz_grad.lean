-- Modified for the Hadamard counting supplement to share the weighted Cauchy–Schwarz proof.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory Filter

namespace Commons.Analysis.GaussianMeasure

/-- Let `a`, `b` and `w` be pointwise nonnegative and almost everywhere measurable with
respect to `μ`. If `a ^ 2 * w` and `b ^ 2 * w` are integrable with respect to `μ`, then
`∫ a * b * w ≤ sqrt (∫ a ^ 2 * w) * sqrt (∫ b ^ 2 * w)`, where all integrals use `μ`. -/
theorem weighted_cauchy_schwarz {α : Type*} [MeasurableSpace α] (μ : Measure α) (a b w : α → ℝ)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hameas : AEMeasurable a μ) (hbmeas : AEMeasurable b μ) (hwmeas : AEMeasurable w μ)
    (hai : Integrable (fun x => a x ^ 2 * w x) μ)
    (hbi : Integrable (fun x => b x ^ 2 * w x) μ) :
    ∫ x, a x * b x * w x ∂μ ≤
      Real.sqrt (∫ x, a x ^ 2 * w x ∂μ) * Real.sqrt (∫ x, b x ^ 2 * w x ∂μ) := by
  let A : α → ℝ := fun x => a x * Real.sqrt (w x)
  let B : α → ℝ := fun x => b x * Real.sqrt (w x)
  have hA2 : ∀ x, A x ^ 2 = a x ^ 2 * w x := by
    intro x; simp only [A]; rw [mul_pow, Real.sq_sqrt (hw x)]
  have hB2 : ∀ x, B x ^ 2 = b x ^ 2 * w x := by
    intro x; simp only [B]; rw [mul_pow, Real.sq_sqrt (hw x)]
  have hAB : ∀ x, A x * B x = a x * b x * w x := by
    intro x
    simp only [A, B]
    have hs : Real.sqrt (w x) * Real.sqrt (w x) = w x := by
      rw [← sq, Real.sq_sqrt (hw x)]
    calc a x * Real.sqrt (w x) * (b x * Real.sqrt (w x))
        = a x * b x * (Real.sqrt (w x) * Real.sqrt (w x)) := by ring
      _ = a x * b x * w x := by rw [hs]
  have hAmeas : AEStronglyMeasurable A μ :=
    hameas.aestronglyMeasurable.mul hwmeas.sqrt.aestronglyMeasurable
  have hBmeas : AEStronglyMeasurable B μ :=
    hbmeas.aestronglyMeasurable.mul hwmeas.sqrt.aestronglyMeasurable
  have hAint : Integrable (fun x => A x ^ 2) μ :=
    hai.congr (Filter.Eventually.of_forall fun x => (hA2 x).symm)
  have hBint : Integrable (fun x => B x ^ 2) μ :=
    hbi.congr (Filter.Eventually.of_forall fun x => (hB2 x).symm)
  have hAmem : MemLp A (ENNReal.ofReal (2:ℝ)) μ := by
    rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hAmeas).2 hAint
  have hBmem : MemLp B (ENNReal.ofReal (2:ℝ)) μ := by
    rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hBmeas).2 hBint
  have hAnonneg : 0 ≤ᵐ[μ] A := Filter.Eventually.of_forall fun x => by
    simp only [A]; exact mul_nonneg (ha x) (Real.sqrt_nonneg _)
  have hBnonneg : 0 ≤ᵐ[μ] B := Filter.Eventually.of_forall fun x => by
    simp only [B]; exact mul_nonneg (hb x) (Real.sqrt_nonneg _)
  have hpq : (2:ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq hAnonneg hBnonneg hAmem hBmem
  have hleft : ∫ x, A x * B x ∂μ = ∫ x, a x * b x * w x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => hAB x)
  have hrightA : (∫ x, A x ^ (2:ℝ) ∂μ) ^ ((1:ℝ)/2) = Real.sqrt (∫ x, a x ^ 2 * w x ∂μ) := by
    calc (∫ x, A x ^ (2:ℝ) ∂μ) ^ ((1:ℝ)/2)
        = Real.sqrt (∫ x, A x ^ (2:ℝ) ∂μ) := (Real.sqrt_eq_rpow _).symm
      _ = Real.sqrt (∫ x, a x ^ 2 * w x ∂μ) := by
          congr 1
          apply integral_congr_ae
          filter_upwards with x
          rw [Real.rpow_two, hA2 x]
  have hrightB : (∫ x, B x ^ (2:ℝ) ∂μ) ^ ((1:ℝ)/2) = Real.sqrt (∫ x, b x ^ 2 * w x ∂μ) := by
    calc (∫ x, B x ^ (2:ℝ) ∂μ) ^ ((1:ℝ)/2)
        = Real.sqrt (∫ x, B x ^ (2:ℝ) ∂μ) := (Real.sqrt_eq_rpow _).symm
      _ = Real.sqrt (∫ x, b x ^ 2 * w x ∂μ) := by
          congr 1
          apply integral_congr_ae
          filter_upwards with x
          rw [Real.rpow_two, hB2 x]
  calc ∫ x, a x * b x * w x ∂μ = ∫ x, A x * B x ∂μ := hleft.symm
    _ ≤ (∫ x, A x ^ (2:ℝ) ∂μ) ^ ((1:ℝ)/2) * (∫ x, B x ^ (2:ℝ) ∂μ) ^ ((1:ℝ)/2) := hholder
    _ = Real.sqrt (∫ x, a x ^ 2 * w x ∂μ) * Real.sqrt (∫ x, b x ^ 2 * w x ∂μ) := by
        rw [hrightA, hrightB]


/-- Cauchy–Schwarz for weighted integrals over an arbitrary measure space. -/
lemma sq_integral_mul_le_integral_sq_mul_meas {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a b w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (ha : Integrable (fun x => a x ^ 2 * w x) μ)
    (hb : Integrable (fun x => b x ^ 2 * w x) μ) :
    (∫ x, a x * b x * w x ∂μ) ^ 2
      ≤ (∫ x, a x ^ 2 * w x ∂μ) * (∫ x, b x ^ 2 * w x ∂μ) := by
  by_cases hCint : Integrable (fun x => a x * b x * w x) μ
  · set A : ℝ := ∫ x, a x ^ 2 * w x ∂μ with hAdef
    set B : ℝ := ∫ x, b x ^ 2 * w x ∂μ with hBdef
    set C : ℝ := ∫ x, a x * b x * w x ∂μ with hCdef
    have hA0 : 0 ≤ A := by
      rw [hAdef]; exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hw x))
    have hB0 : 0 ≤ B := by
      rw [hBdef]; exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hw x))
    have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * C + t ^ 2 * B := by
      intro t
      have hg : Integrable (fun x => (2 * t) * (a x * b x * w x)) μ := hCint.const_mul (2 * t)
      have hh : Integrable (fun x => t ^ 2 * (b x ^ 2 * w x)) μ := hb.const_mul (t ^ 2)
      have hcongr : (fun x => (a x + t * b x) ^ 2 * w x)
          =ᵐ[μ] fun x => a x ^ 2 * w x + (2 * t) * (a x * b x * w x)
            + t ^ 2 * (b x ^ 2 * w x) := by
        filter_upwards with x
        ring
      have hval : (∫ x, (a x + t * b x) ^ 2 * w x ∂μ) = A + 2 * t * C + t ^ 2 * B := by
        rw [integral_congr_ae hcongr]
        rw [show (∫ x, a x ^ 2 * w x + (2 * t) * (a x * b x * w x)
              + t ^ 2 * (b x ^ 2 * w x) ∂μ)
            = ∫ x, ((fun y => a y ^ 2 * w y) + (fun y => (2 * t) * (a y * b y * w y))) x
                + (fun y => t ^ 2 * (b y ^ 2 * w y)) x ∂μ from rfl]
        rw [integral_add (ha.add hg) hh, integral_add' ha hg]
        rw [integral_const_mul, integral_const_mul, ← hAdef, ← hCdef, ← hBdef]
      have hnonneg : 0 ≤ ∫ x, (a x + t * b x) ^ 2 * w x ∂μ :=
        integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hw x))
      rw [hval] at hnonneg
      exact hnonneg
    have hmain : C ^ 2 ≤ A * B := by
      by_cases hBzero : B = 0
      · have hC0 : C = 0 := by
          by_contra hCne
          have h2C : (2 : ℝ) * C ≠ 0 := mul_ne_zero (by norm_num) hCne
          have h := hquad (-(A + 1) / (2 * C))
          have heq : A + 2 * (-(A + 1) / (2 * C)) * C + (-(A + 1) / (2 * C)) ^ 2 * B = -1 := by
            rw [hBzero]
            field_simp
            ring
          linarith [h, heq]
        rw [hC0, hBzero]
        norm_num
      · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBzero)
        have h := hquad (-(C / B))
        have heq : A + 2 * (-(C / B)) * C + (-(C / B)) ^ 2 * B = A - C ^ 2 / B := by
          field_simp
          ring
        have hstep : 0 ≤ A - C ^ 2 / B := by linarith [h, heq]
        have h3 : C ^ 2 / B ≤ A := by linarith [hstep]
        exact (div_le_iff₀ hBpos).mp h3
    exact hmain
  · rw [integral_undef hCint]
    have hA0 : 0 ≤ ∫ x, a x ^ 2 * w x ∂μ :=
      integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hw x))
    have hB0 : 0 ≤ ∫ x, b x ^ 2 * w x ∂μ :=
      integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hw x))
    have hmul : 0 ≤ (∫ x, a x ^ 2 * w x ∂μ) * (∫ x, b x ^ 2 * w x ∂μ) := mul_nonneg hA0 hB0
    simpa using hmul

end Commons.Analysis.GaussianMeasure
