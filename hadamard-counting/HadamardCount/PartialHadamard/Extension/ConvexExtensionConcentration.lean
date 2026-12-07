/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.ConvexExtensionMeasure
import HadamardCount.LatticePoints.LogConcaveSubgaussian
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Subgaussian bounds for `μ_S`

If `∑_{j∉S} (c_j · θ)² ≥ α ‖θ‖²` with `α > 0`, the Prékopa–Leindler inequality makes every
linear function `⟨u, θ⟩` subgaussian under `μ_S` with variance proxy `‖u‖² / α`, and so
`E_{μ_S}[⟨u, θ⟩²] ≤ ‖u‖² / α`.
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

/-- If `∑_{j∉S} (c_j · θ)² ≥ α ‖θ‖²` with `α > 0`, then `⟨u, θ⟩` is subgaussian under `μ_S` with
variance proxy `‖u‖² / α`, by the Prékopa–Leindler inequality. -/
theorem convexExtensionMeasure_subgaussian {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n))
    (α : ℝ) (hα : 0 < α) (hGram : ∀ x, α*‖x‖^2 ≤ retainedSquares A S x)
    (u : ExtensionSpace k) :
    HasSubgaussianMGF (fun x => ⟪u,x⟫_ℝ)
      ⟨α⁻¹ * ‖u‖^2, by positivity⟩ (convexExtensionMeasure A S) := by
  let f := convexExtensionDensity A S
  let Z := convexExtensionPartition A S
  have hp : 0 < Z := convexExtensionPartition_pos A S α hα hGram
  have he : ∀ x, f (-x)=f x := by
    intro x
    simp [f, convexExtensionDensity, convexExtensionWeight, convexExtensionSum_even]
  have hf : Continuous f := by
    exact ((convexExtensionSum_continuous A S).neg.rexp).div_const Z
  have hfpos (x : ExtensionSpace k) : 0 < f x := div_pos (Real.exp_pos _) hp
  have hLog (x : ExtensionSpace k) : -Real.log (f x) - α/2*‖x‖^2 =
      (convexExtensionSum A S x - α/2*‖x‖^2) + Real.log Z := by
    change -Real.log (Real.exp (-convexExtensionSum A S x)/Z) - α/2*‖x‖^2 = _
    rw [Real.log_div (Real.exp_ne_zero _) hp.ne', Real.log_exp]
    ring
  have hconv : ConvexOn ℝ Set.univ (fun x => -Real.log (f x) - α/2*‖x‖^2) := by
    simp_rw [hLog]
    exact (convexExtensionSum_strongConvex A S α hGram).add (convexOn_const _ convex_univ)
  have hmgf := HadamardCount.LatticePoints.evenStrongLogConcave_mgf f hf.measurable
    hfpos he (convexExtensionDensity_integral A S hp) α hα hconv
  refine ⟨fun t => (hmgf u t).1, fun t => ?_⟩
  change (∫ x, Real.exp (t*⟪u,x⟫_ℝ) ∂volume.withDensity
      (fun x => ENNReal.ofReal (f x))) ≤ Real.exp (α⁻¹*‖u‖^2*t^2/2)
  calc
    _ ≤ Real.exp (α⁻¹*t^2*‖u‖^2/2) := (hmgf u t).2
    _ = _ := by congr 1; ring

private theorem one_add_sq_half_le_cosh (z : ℝ) : 1+z^2/2 ≤ Real.cosh z := by
  let h := z/2
  have hsq : h^2 ≤ Real.sinh h^2 := by
    by_cases hh : 0 ≤ h
    · have hle := Real.self_le_sinh_iff.mpr hh
      exact (sq_le_sq₀ hh (hh.trans hle)).2 hle
    · have hn : 0 ≤ -h := neg_nonneg.mpr (le_of_not_ge hh)
      have hl := Real.self_le_sinh_iff.mpr hn
      have hh' := (sq_le_sq₀ hn (hn.trans hl)).2 hl
      simpa only [Real.sinh_neg, neg_sq] using hh'
  have he : Real.cosh z = 1+2*(Real.sinh h)^2 := by
    have hz : z=2*h := by dsimp [h]; ring
    conv_lhs => rw [hz, Real.cosh_two_mul, Real.cosh_sq]
    ring
  rw [he]
  dsimp [h] at hsq ⊢
  nlinarith

/-- A subgaussian random variable has an integrable square. -/
theorem subgaussian_integrable_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) : Integrable (fun x => (X x)^2) μ :=
  integrable_pow_of_mem_interior_integrableExpSet (by simp [h.integrableExpSet_eq_univ]) 2

/-- A subgaussian random variable with variance proxy `c` has `E[X²] ≤ c`. -/
theorem secondMoment_le_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) :
    (∫ x, (X x)^2 ∂μ) ≤ (c : ℝ) := by
  have hX := subgaussian_integrable_sq h
  have hraw (s : ℝ) (hs : 0 < s) :
      (∫ x, (X x)^2 ∂μ) ≤ (Real.exp ((c : ℝ)*s)-1)/s := by
    let t := Real.sqrt (2*s)
    have hT : t^2=2*s := Real.sq_sqrt (by positivity)
    have hpoint (x : Ω) :
        1+s*(X x)^2 ≤ (Real.exp (t*X x)+Real.exp ((-t)*X x))/2 := by
      have hh := one_add_sq_half_le_cosh (t*X x)
      rw [Real.cosh_eq, mul_pow, hT] at hh
      simpa only [neg_mul] using (show
        1+s*(X x)^2 ≤ (Real.exp (t*X x)+Real.exp (-(t*X x)))/2 by linarith)
    have hintl : Integrable (fun x => 1+s*(X x)^2) μ :=
      (integrable_const 1).add (hX.const_mul s)
    have hintr : Integrable (fun x => (Real.exp (t*X x)+Real.exp ((-t)*X x))/2) μ :=
      ((h.integrable_exp_mul t).add (h.integrable_exp_mul (-t))).div_const _
    have hl :
        (∫ x, 1+s*(X x)^2 ∂μ) = 1+s*(∫ x, (X x)^2 ∂μ) := by
      rw [integral_add (integrable_const 1) (hX.const_mul s), integral_const_mul]
      simp
    have hr :
        (∫ x, (Real.exp (t*X x)+Real.exp ((-t)*X x))/2 ∂μ) =
          (mgf X μ t+mgf X μ (-t))/2 := by
      rw [integral_div, integral_add (h.integrable_exp_mul t) (h.integrable_exp_mul (-t))]
      rfl
    have hI := integral_mono hintl hintr hpoint
    rw [hl, hr] at hI
    have hh := h.mgf_le t
    have hh' := h.mgf_le (-t)
    rw [hT, show (c:ℝ)*(2*s)/2 = (c:ℝ)*s by ring] at hh
    rw [neg_sq, hT, show (c:ℝ)*(2*s)/2 = (c:ℝ)*s by ring] at hh'
    exact (le_div_iff₀ hs).2 (by linarith)
  have hderiv : HasDerivAt (fun s : ℝ => Real.exp ((c:ℝ)*s)) (c:ℝ) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul (c:ℝ)).exp
  have hlim : Tendsto (fun s : ℝ => (Real.exp ((c:ℝ)*s)-1)/s) (𝓝[>]0) (𝓝 (c:ℝ)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hraw s hs

/-- If `∑_{j∉S} (c_j · θ)² ≥ α ‖θ‖²` with `α > 0`, then `E_{μ_S}[⟨u, θ⟩²] ≤ ‖u‖² / α`. -/
theorem convexExtensionMeasure_linear_secondMoment {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n))
    (α : ℝ) (hα : 0 < α) (hGram : ∀ x, α*‖x‖^2 ≤ retainedSquares A S x)
    (u : ExtensionSpace k) :
    (∫ x, (⟪u,x⟫_ℝ)^2 ∂convexExtensionMeasure A S) ≤ α⁻¹*‖u‖^2 := by
  let _ : IsProbabilityMeasure (convexExtensionMeasure A S) :=
    convexExtensionMeasure_probability A S α hα hGram
  exact secondMoment_le_of_subgaussian (convexExtensionMeasure_subgaussian A S α hα hGram u)

end HadamardCount.PartialHadamard
