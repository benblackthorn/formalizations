-- Modified for the Hadamard counting supplement. Use the shared Hermite-product growth estimate.
-- Modified for the Hadamard counting supplement. Remove the boundedness premise from
-- `integrable_mehler_data` and its call to `integrable_gaussian_mul_gauge_of_norm_le`.
-- Redundant public imports removed for the Hadamard counting supplement.
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Commons.Analysis.GaussianMeasure.integrable_gaussian_smul_of_norm_le
public import Submission.Fix.IntegrableGaussianMulGauge
public import Submission.Commons.Analysis.GaussianMeasure.ou_semigroup_contDiff_bounded

@[expose] public section

/-!
# Integrability against the Mehler kernel

Finite Hermite sums and their gauges are integrable against each
Gaussian slice of the Mehler kernel.
-/

open MeasureTheory Polynomial
open scoped BigOperators

namespace Commons.Analysis.GaussianMeasure

noncomputable section

/-!
## Integrability of the Mehler data

For `|ρ| < 1`, the Gaussian weight `y ↦ exp(-‖y - ρ•x‖²/(2(1-ρ²)))` times a finite
vector-valued Hermite sum is integrable on `ℝ^N`. The weight times the gauge of the
sum is also integrable when `K` is convex, balanced, absorbing and contains
`0`. Both estimates use continuity and polynomial growth of the Hermite sum.
-/

/-- The finite Hermite sum `∑_{α ∈ s} (∏ i, hermite_{α i}(y i)) • C α` grows at most
polynomially. -/
private lemma hermite_sum_norm_bound {n N : ℕ} (s : Finset (Fin N → ℕ))
    (C : (Fin N → ℕ) → EuclideanSpace ℝ (Fin n)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ D : ℕ, ∀ y : EuclideanSpace ℝ (Fin N),
      ‖∑ α ∈ s, ((∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α)‖
        ≤ A * (1 + ‖y‖) ^ D := by
  classical
  choose cc hcc0 hcc using abs_prod_aeval_hermite_le
  refine ⟨∑ α ∈ s, cc α * ‖C α‖, ?_, ∑ α ∈ s, ∑ i, α i, ?_⟩
  · exact Finset.sum_nonneg (fun α _ => mul_nonneg (hcc0 α) (norm_nonneg _))
  · intro y
    have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by have := norm_nonneg y; linarith
    calc ‖∑ α ∈ s, ((∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α)‖
        ≤ ∑ α ∈ s, ‖(∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α‖ :=
          norm_sum_le s _
      _ = ∑ α ∈ s, |∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))| * ‖C α‖ := by
          apply Finset.sum_congr rfl; intro α _
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ α ∈ s, (cc α * (1 + ‖y‖) ^ (∑ i, α i)) * ‖C α‖ := by
          apply Finset.sum_le_sum; intro α _
          exact mul_le_mul_of_nonneg_right
            (hcc α (fun i => y i) ‖y‖ (norm_nonneg y) (fun i => by
              simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) y i)))
            (norm_nonneg _)
      _ ≤ ∑ α ∈ s, (cc α * (1 + ‖y‖) ^ (∑ α' ∈ s, ∑ i, α' i)) * ‖C α‖ := by
          apply Finset.sum_le_sum; intro α hα
          have hle : ∑ i, α i ≤ ∑ α' ∈ s, ∑ i, α' i :=
            Finset.single_le_sum (fun b _ => Nat.zero_le _) hα
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hle) (hcc0 α)) (norm_nonneg _)
      _ = (∑ α ∈ s, cc α * ‖C α‖) * (1 + ‖y‖) ^ (∑ α ∈ s, ∑ i, α i) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro α _; ring

/-! ### The main statement -/

theorem integrable_mehler_data {n N : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (hKcvx : Convex ℝ K) (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (hKabs : Absorbent ℝ K) (hKbal : Balanced ℝ K)
    (ρ : ℝ) (hρ : ρ ^ 2 < 1) (s : Finset (Fin N → ℕ))
    (C : (Fin N → ℕ) → EuclideanSpace ℝ (Fin n)) :
    (∀ x : EuclideanSpace ℝ (Fin N),
        MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin N) =>
          (Real.exp (-‖y - ρ • x‖ ^ 2 / (2 * (1 - ρ ^ 2))) : ℝ) •
            (∑ α ∈ s, ((∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α)))
          MeasureTheory.volume) ∧
    (∀ x : EuclideanSpace ℝ (Fin N),
        MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin N) =>
          Real.exp (-‖y - ρ • x‖ ^ 2 / (2 * (1 - ρ ^ 2))) *
            gauge K (∑ α ∈ s, ((∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α)))
          MeasureTheory.volume) := by
  classical
  obtain ⟨A, hA0, D, hΦbound⟩ := hermite_sum_norm_bound s C
  have hΦcont : Continuous (fun y : EuclideanSpace ℝ (Fin N) =>
      ∑ α ∈ s, ((∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α)) := by
    fun_prop
  have ha : 0 < 1 / (2 * (1 - ρ ^ 2)) := by
    have : 0 < 1 - ρ ^ 2 := by linarith
    positivity
  constructor
  · intro x
    refine (integrable_gaussian_smul_of_norm_le
        (Φ := fun y : EuclideanSpace ℝ (Fin N) =>
          ∑ α ∈ s, ((∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α))
        hΦcont hA0 hΦbound (1 / (2 * (1 - ρ ^ 2))) ha (ρ • x)).congr ?_
    filter_upwards with y
    rw [show -(1 / (2 * (1 - ρ ^ 2))) * ‖y - ρ • x‖ ^ 2
          = -‖y - ρ • x‖ ^ 2 / (2 * (1 - ρ ^ 2)) by ring]
  · intro x
    refine (integrable_gaussian_mul_gauge_of_norm_le K hKcvx hK0 hKabs hKbal
        (Φ := fun y : EuclideanSpace ℝ (Fin N) =>
          ∑ α ∈ s, ((∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α))
        hΦcont hA0 hΦbound (1 / (2 * (1 - ρ ^ 2))) ha (ρ • x)).congr ?_
    filter_upwards with y
    rw [show -(1 / (2 * (1 - ρ ^ 2))) * ‖y - ρ • x‖ ^ 2
          = -‖y - ρ • x‖ ^ 2 / (2 * (1 - ρ ^ 2)) by ring]

end

end Commons.Analysis.GaussianMeasure
