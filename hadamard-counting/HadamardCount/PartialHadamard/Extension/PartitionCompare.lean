/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.PartialHadamard.Extension.ConvexExtensionConcentration
public import HadamardCount.PartialHadamard.Extension.GaussianBase
public import HadamardCount.Statements.Basic

/-!
# Steps 2 and 3 of the proof of Lemma 4.2: bounds on the normalizing integrals

For a sign matrix with `n > 0` and `∑_j (c_j · θ)² = n ‖θ‖²` for all `θ`, the Gaussian comparison
uses `R(x) ≤ x⁴/6` and the fourth moment to give `Z_∅ ≥ (2π/n)^(k/2) e^(-k²/(2n))`.
For a sign matrix and `α > 0`, `∑_{j∉S} (c_j · θ)² ≥ α ‖θ‖²` for all `θ` gives
`Z_S ≤ e^((k/α)|S|) Z_∅`.
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

/-- The column `c_j` of `A` as a vector of `ℝ^k`. -/
@[expose]
def columnVector {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (j : Fin n) : ExtensionSpace k :=
  WithLp.toLp 2 (fun i => (A i j : ℝ))

@[simp] theorem columnVector_inner {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (j : Fin n) (x : ExtensionSpace k) :
    ⟪columnVector A j,x⟫_ℝ = phaseLinear A j x := by
  simp [phaseLinear, columnVector, PiLp.inner_apply, mul_comm]

theorem columnVector_normSq {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (hSign : IsSignMatrix k n A) (j : Fin n) :
    ‖columnVector A j‖^2 = (k : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h (i : Fin k) : (columnVector A j i)^2 = 1 := by
    change ((A i j : ℤ) : ℝ)^2 = 1
    rcases hSign i j with hi | hi <;> norm_num [hi]
  simp [h]

theorem convexExtensionMeasure_integral_eq {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n))
    (hp : 0 < convexExtensionPartition A S) (f : ExtensionSpace k → ℝ) :
    (∫ x, f x ∂convexExtensionMeasure A S) =
      (∫ x, convexExtensionWeight A S x * f x) / convexExtensionPartition A S := by
  unfold convexExtensionMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by
    exact ((convexExtensionSum_continuous A S).neg.rexp.div_const
      (convexExtensionPartition A S)).measurable.ennreal_ofReal) (by simp)]
  have h (x : ExtensionSpace k) : 0 ≤ convexExtensionDensity A S x :=
    div_nonneg (Real.exp_nonneg _) hp.le
  rw [← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  change (ENNReal.ofReal (convexExtensionDensity A S x)).toReal * f x = _
  rw [ENNReal.toReal_ofReal (h x)]
  exact div_mul_eq_mul_div _ _ _

private theorem convexExtension_bounds (x : ℝ) : 0 ≤ convexExtension x ∧
    convexExtension x ≤ x^2 := by
  obtain ⟨h0, h1, h2⟩ := convexExtensionResidual_bounds x
  unfold convexExtension
  constructor <;> linarith [sq_nonneg x]

private noncomputable def totalResidual {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (x : ExtensionSpace k) : ℝ :=
  ∑ j, convexExtensionResidual (phaseLinear A j x)

/-- For a sign matrix with `n > 0` and `∑_j (c_j · θ)² = n ‖θ‖²` for all `θ`,
`Z_∅ ≥ (2π/n)^(k/2) e^(-k²/(2n))`. -/
theorem convexExtensionPartition_lower {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (hn : 0 < n) (hSign : IsSignMatrix k n A)
    (hGram : ∀ x, retainedSquares A ∅ x = (n:ℝ)*‖x‖^2) :
    isotropicGaussianIntegral k n * Real.exp (-(k:ℝ)^2/(2*(n:ℝ))) ≤
      convexExtensionPartition A ∅ := by
  have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  let μ := isotropicGaussian k n
  let _ : IsProbabilityMeasure μ := isotropicGaussian_probability k hn'
  have hr0 (x : ExtensionSpace k) : 0 ≤ totalResidual A x :=
    Finset.sum_nonneg (fun j _ => (convexExtensionResidual_bounds _).1)
  have hrI (j : Fin n) : Integrable
      (fun x => convexExtensionResidual (phaseLinear A j x)) μ := by
    have hi :=
      (isotropicGaussian_projection_integrable_pow hn' (columnVector A j) 4).div_const
        (6:ℝ)
    apply hi.mono' (convexExtensionResidual_continuous.comp
      (phaseLinear A j).continuous_of_finiteDimensional).aestronglyMeasurable
    refine ae_of_all _ (fun x => ?_)
    change ‖convexExtensionResidual (phaseLinear A j x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (convexExtensionResidual_bounds _).1,
      columnVector_inner]
    exact (convexExtensionResidual_bounds _).2.2
  have hr : Integrable (totalResidual A) μ := integrable_finsetSum _ (fun j _ => hrI j)
  have hb :
      (∫ x, totalResidual A x ∂μ) ≤ (k:ℝ)^2/(2*(n:ℝ)) := by
    unfold totalResidual
    rw [integral_finsetSum _ (fun j _ => hrI j)]
    calc
      _ ≤ ∑ j : Fin n, ((k:ℝ)/(n:ℝ))^2/2 := by
        apply Finset.sum_le_sum
        intro j hj
        have h := integral_mono (hrI j)
          ((isotropicGaussian_projection_integrable_pow hn'
            (columnVector A j) 4).div_const (6:ℝ))
          (fun x => (convexExtensionResidual_bounds (phaseLinear A j x)).2.2.trans_eq
            (by rw [columnVector_inner]))
        rw [integral_div, isotropicGaussian_fourth_moment hn',
          columnVector_normSq A hSign j] at h
        linarith
      _ = _ := by simp; field_simp [hn'.ne']
  have hJ := exp_neg_le_integral_of_mean_le hr (ae_of_all _ hr0) hb
  rw [show -((k:ℝ)^2/(2*(n:ℝ)))=-(k:ℝ)^2/(2*(n:ℝ)) by ring] at hJ
  rw [isotropicGaussian_integral_eq_weight k hn' _] at hJ
  have hE (x : ExtensionSpace k) :
      isotropicGaussianWeight (n : ℝ) x * Real.exp (-totalResidual A x) =
        convexExtensionWeight A ∅ x := by
    unfold isotropicGaussianWeight convexExtensionWeight
    rw [← Real.exp_add]
    congr 1
    have h : convexExtensionSum A ∅ x = (n:ℝ)/2*‖x‖^2+totalResidual A x := by
      unfold convexExtensionSum convexExtension totalResidual
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sdiff_empty]
      have hh := hGram x
      simp [retainedSquares] at hh
      linarith
    linarith
  simp_rw [hE] at hJ
  rw [mul_comm]
  exact (le_div_iff₀ (isotropicGaussianIntegral_pos k hn')).1 hJ

/-- For a sign matrix with `∑_{j∉S} (c_j · θ)² ≥ α ‖θ‖²`, `α > 0`, the normalizing integral
satisfies `Z_S ≤ e^((k/α)|S|) Z_∅`. -/
theorem convexExtensionPartition_ratio {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (S : Finset (Fin n)) (α : ℝ) (hα : 0 < α)
    (hSign : IsSignMatrix k n A)
    (hGram : ∀ x, α*‖x‖^2 ≤ retainedSquares A S x) :
    convexExtensionPartition A S ≤
      Real.exp ((k:ℝ)/α*(S.card:ℝ)) * convexExtensionPartition A ∅ := by
  let μ := convexExtensionMeasure A S
  let _ : IsProbabilityMeasure μ := convexExtensionMeasure_probability A S α hα hGram
  have hZ := convexExtensionPartition_pos A S α hα hGram
  let W (x : ExtensionSpace k) := ∑ j ∈ S, convexExtension (phaseLinear A j x)
  have hi (j : Fin n) : Integrable
      (fun x => convexExtension (phaseLinear A j x)) μ := by
    have hh := (subgaussian_integrable_sq (convexExtensionMeasure_subgaussian A S α hα hGram
      (columnVector A j)))
    have hCont : Continuous convexExtension :=
      (by fun_prop : Continuous (fun x : ℝ => x^2/2)).add convexExtensionResidual_continuous
    apply hh.mono' (hCont.comp
      (phaseLinear A j).continuous_of_finiteDimensional).aestronglyMeasurable
    exact ae_of_all _ (fun x => by
      change ‖convexExtension (phaseLinear A j x)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (convexExtension_bounds _).1, columnVector_inner]
      exact (convexExtension_bounds _).2)
  have hWI : Integrable W μ := integrable_finsetSum S (fun j _ => hi j)
  have hW0 : ∀ᵐ x ∂μ, 0 ≤ W x := ae_of_all _ (fun x =>
    Finset.sum_nonneg (fun j _ => (convexExtension_bounds _).1))
  have hMean :
      (∫ x, W x ∂μ) ≤ (k:ℝ)/α*(S.card:ℝ) := by
    unfold W
    rw [integral_finsetSum S (fun j _ => hi j)]
    calc
      _ ≤ ∑ _ ∈ S, (k:ℝ)/α := by
        apply Finset.sum_le_sum
        intro j hj
        have hu := convexExtensionMeasure_linear_secondMoment A S α hα hGram
          (columnVector A j)
        have hc := integral_mono (hi j)
          (subgaussian_integrable_sq (convexExtensionMeasure_subgaussian A S α hα hGram
            (columnVector A j)))
          (fun x => (convexExtension_bounds (phaseLinear A j x)).2.trans_eq
            (by rw [columnVector_inner]))
        rw [columnVector_normSq A hSign j] at hu
        simpa [div_eq_inv_mul] using hc.trans hu
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hJ := exp_neg_le_integral_of_mean_le hWI hW0 hMean
  rw [convexExtensionMeasure_integral_eq A S hZ _] at hJ
  have he (x : ExtensionSpace k) : convexExtensionWeight A S x * Real.exp (-W x) =
      convexExtensionWeight A ∅ x := by
    unfold convexExtensionWeight
    rw [← Real.exp_add]
    congr 1
    have h : convexExtensionSum A S x + W x = convexExtensionSum A ∅ x := by
      simp [convexExtensionSum, W]
    linarith
  simp_rw [he] at hJ
  have h := (le_div_iff₀ hZ).1 hJ
  rw [Real.exp_neg] at h
  rw [mul_comm (Real.exp ((k:ℝ)/α*(S.card:ℝ)))]
  apply (div_le_iff₀ (Real.exp_pos ((k:ℝ)/α*(S.card:ℝ)))).1
  simpa [convexExtensionPartition, div_eq_inv_mul] using h

end HadamardCount.PartialHadamard
