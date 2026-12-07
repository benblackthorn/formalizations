-- Modified for the Hadamard counting supplement. Use the common definition of a Hermite product.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Commons.Analysis.GaussianMeasure.multivariate_hermite_orthogonal
public import Submission.Commons.Analysis.GaussianMeasure.multivariate_hermite_norm
public import Submission.HermiteProductMemLp
public import Submission.Commons.Analysis.GaussianMeasure.integrable_exp_neg_norm_sq_half

@[expose] public section

/-!
# Orthogonality of finite Hermite sums

The products `herm α x = ∏ᵢ H_{αᵢ}(xᵢ)` are orthogonal for the Gaussian
weight `μ N` on `EuclideanSpace ℝ (Fin N)`. This weight is
`(2π)^{N/2}` times the centered Gaussian probability measure with covariance `I`.
Finite Hermite sums satisfy the corresponding squared-norm and inner-product identities.
-/

open MeasureTheory Polynomial
open scoped BigOperators ENNReal

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

namespace Submission.GaussianChaos

noncomputable def μ (N : ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)))

/-- The squared `L²(μ N)`-norm (energy) of `herm α`. -/
noncomputable def energy {N : ℕ} (α : Fin N → ℕ) : ℝ :=
  (∏ i, ((α i).factorial : ℝ)) * Real.sqrt (2 * Real.pi) ^ N

theorem energy_pos {N : ℕ} (α : Fin N → ℕ) : 0 < energy α := by
  have h1 : (0 : ℝ) < ∏ i, ((α i).factorial : ℝ) := by
    apply Finset.prod_pos
    intro i _
    exact_mod_cast Nat.factorial_pos (α i)
  have h2 : (0 : ℝ) < Real.sqrt (2 * Real.pi) ^ N := by positivity
  exact mul_pos h1 h2


/-- `μ N` is a finite measure (the Gaussian weight has finite total mass). -/
instance instIsFiniteMeasure (N : ℕ) : IsFiniteMeasure (μ N) := by
  rw [μ]
  refine MeasureTheory.isFiniteMeasure_withDensity ?_
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (Commons.Analysis.GaussianMeasure.integrable_exp_neg_norm_sq_half (n := N))
    (Filter.Eventually.of_forall fun x => Real.exp_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- Bridge: integrals against `μ N` are the usual Gaussian-weighted Lebesgue integrals. -/
theorem integral_μ (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ x, f x ∂μ N = ∫ x, f x * Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [μ, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  ring

theorem integral_herm_sq {N : ℕ} (α : Fin N → ℕ) :
    ∫ x, (herm α x) ^ 2 ∂μ N = energy α := by
  rw [integral_μ, energy]
  simpa only [herm] using
    (Commons.Analysis.GaussianMeasure.multivariate_hermite_norm (m := N) α)

theorem integral_herm_mul_herm {N : ℕ} {α β : Fin N → ℕ} (h : α ≠ β) :
    ∫ x, herm α x * herm β x ∂μ N = 0 := by
  rw [integral_μ]
  simpa only [herm] using
    (Commons.Analysis.GaussianMeasure.multivariate_hermite_orthogonal (m := N) α β h)

theorem memLp_herm {N : ℕ} (α : Fin N → ℕ) : MemLp (herm α) 2 (μ N) := by
  have h := Commons.Analysis.GaussianMeasure.memLp_hermite_product (N := N) α
  simp only [herm, μ] at h ⊢
  exact h

theorem integrable_herm_mul_herm {N : ℕ} (α β : Fin N → ℕ) :
    Integrable (fun x => herm α x * herm β x) (μ N) :=
  (memLp_herm α).integrable_mul (memLp_herm β)






/-! ### Inner products and squared norms of finite vector-valued Hermite sums -/

section Vector

variable {n : ℕ}

/-- A finite Hermite sum `x ↦ ∑_{α ∈ s} H_α(x) • C_α` with values in Euclidean `ℝⁿ`. -/
noncomputable def hermSum {N : ℕ} (s : Finset (Fin N → ℕ))
    (C : (Fin N → ℕ) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n) :=
  fun x => ∑ α ∈ s, (herm α x) • C α


set_option maxHeartbeats 4000000 in
/-- The Gaussian `L²` inner product of two finite Hermite sums with values in Euclidean `ℝⁿ`. -/
theorem integral_inner_finset_sum {N : ℕ} (s : Finset (Fin N → ℕ))
    (C D : (Fin N → ℕ) → EuclideanSpace ℝ (Fin n)) :
    ∫ x, inner ℝ (hermSum s C x) (hermSum s D x) ∂μ N
      = ∑ α ∈ s, (inner ℝ (C α) (D α)) * energy α := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N), inner ℝ (hermSum s C x) (hermSum s D x)
        = ∑ α ∈ s, ∑ β ∈ s, inner ℝ (C α) (D β) * (herm α x * herm β x) := by
    intro x
    simp only [hermSum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun α hα => ?_
    rw [MeasureTheory.integral_finsetSum]
    · rw [Finset.sum_eq_single α]
      · rw [MeasureTheory.integral_const_mul]
        rw [show (fun x : EuclideanSpace ℝ (Fin N) => herm α x * herm α x)
            = (fun x => (herm α x) ^ 2) from by funext x; ring, integral_herm_sq]
      · intro β _ hβ
        rw [MeasureTheory.integral_const_mul, integral_herm_mul_herm (Ne.symm hβ), mul_zero]
      · intro h
        exact absurd hα h
    · intro β _
      exact (integrable_herm_mul_herm α β).const_mul _
  · intro α _
    exact MeasureTheory.integrable_finsetSum s fun β _ =>
      (integrable_herm_mul_herm α β).const_mul _

set_option maxHeartbeats 4000000 in
/-- The squared Gaussian `L²` norm of a finite Hermite sum with values in Euclidean `ℝⁿ`. -/
theorem integral_norm_sq_finset_sum {N : ℕ} (s : Finset (Fin N → ℕ))
    (C : (Fin N → ℕ) → EuclideanSpace ℝ (Fin n)) :
    ∫ x, ‖hermSum s C x‖ ^ 2 ∂μ N = ∑ α ∈ s, ‖C α‖ ^ 2 * energy α := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N), ‖hermSum s C x‖ ^ 2
        = inner ℝ (hermSum s C x) (hermSum s C x) := by
    intro x
    rw [real_inner_self_eq_norm_sq]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  rw [integral_inner_finset_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [real_inner_self_eq_norm_sq]

end Vector

end Submission.GaussianChaos
