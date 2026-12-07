-- Modified for the Hadamard counting supplement to share the weighted Cauchy–Schwarz proof.
-- Redundant public imports removed for the Hadamard counting supplement.
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Commons.Analysis.GaussianMeasure.mehler_operator_contraction_l2
public import Submission.Fix.MemLpGaugeHermiteSum

@[expose] public section

/-!
# Square integrability of Mehler averages

Let `K` be convex, balanced, absorbent and von Neumann bounded, with zero in `K`.
For `ρ² < 1`, the Mehler average of the gauge of a finite Hermite sum is
square-integrable against the Gaussian weight `exp (-‖x‖² / 2)`.
-/

open MeasureTheory
open scoped ENNReal
open scoped BigOperators

namespace Commons.Analysis.GaussianMeasure

theorem integrable_mehler_sq {n N : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (hKcvx : Convex ℝ K) (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (hKabs : Absorbent ℝ K) (hKbdd : Bornology.IsVonNBounded ℝ K) (hKbal : Balanced ℝ K)
    (ρ : ℝ) (hρ : ρ ^ 2 < 1) (s : Finset (Fin N → ℕ))
    (C : (Fin N → ℕ) → EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin N) =>
      (∫ y : EuclideanSpace ℝ (Fin N), (2 * Real.pi * (1 - ρ ^ 2)) ^ (-(N : ℝ) / 2) *
          Real.exp (-‖y - ρ • x‖ ^ 2 / (2 * (1 - ρ ^ 2))) *
          gauge K (∑ α ∈ s, ((∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α))
        ∂MeasureTheory.volume) ^ 2 *
      Real.exp (-‖x‖ ^ 2 / 2)) MeasureTheory.volume := by
  have hs2pos : (0 : ℝ) < 1 - ρ ^ 2 := by linarith
  have hsum : ρ ^ 2 + (1 - ρ ^ 2) = 1 := by ring
  obtain ⟨M, hMpos, hgauge_cont, _hgauge_bound⟩ := exists_gauge_bound hKcvx hK0 hKabs hKbal
  have hcontφ : ∀ α : Fin N → ℕ, Continuous (fun y : EuclideanSpace ℝ (Fin N) =>
      ∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) := by
    intro α
    exact continuous_finsetProd Finset.univ (fun i _ =>
      (Polynomial.continuous_aeval (Polynomial.hermite (α i))).comp
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin N => ℝ))))
  have hScont : Continuous (fun y : EuclideanSpace ℝ (Fin N) =>
      ∑ α ∈ s, (∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α) := by
    refine continuous_finsetSum s (fun α _ => ?_)
    exact (hcontφ α).smul continuous_const
  have hfmeas : Measurable (fun y : EuclideanSpace ℝ (Fin N) =>
      gauge K (∑ α ∈ s, (∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α)) :=
    (hgauge_cont.comp hScont).measurable
  have hdens_meas : Measurable (fun x : EuclideanSpace ℝ (Fin N) =>
      ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (by fun_prop))
  have hmemLp : MemLp (fun y : EuclideanSpace ℝ (Fin N) =>
      gauge K (∑ α ∈ s, (∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α)) 2
      (volume.withDensity (fun x : EuclideanSpace ℝ (Fin N) =>
        ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)))) :=
    memLp_gauge_hermite_sum K hKcvx hK0 hKabs hKbdd hKbal s C
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin N) =>
      (gauge K (∑ α ∈ s, (∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α)) ^ 2 *
      Real.exp (-‖y‖ ^ 2 / 2)) volume := by
    have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin N) =>
        (gauge K (∑ α ∈ s, (∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α)) ^ 2)
        (volume.withDensity (fun x : EuclideanSpace ℝ (Fin N) =>
          ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)))) :=
      (memLp_two_iff_integrable_sq hmemLp.aestronglyMeasurable).mp hmemLp
    rw [integrable_withDensity_iff hdens_meas (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))] at h1
    refine h1.congr ?_
    filter_upwards with y
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have haux := (mehler_square_integrable_and_le ρ (1 - ρ ^ 2) hs2pos hsum
      (fun y : EuclideanSpace ℝ (Fin N) =>
        gauge K (∑ α ∈ s, (∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α))
      hfmeas hint).1
  refine haux.congr ?_
  filter_upwards with x
  have hkey : (2 * Real.pi * (1 - ρ ^ 2)) ^ (-(N : ℝ) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin N),
          Real.exp (-‖y - ρ • x‖ ^ 2 / (2 * (1 - ρ ^ 2))) *
            gauge K (∑ α ∈ s, (∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α)
      = ∫ y : EuclideanSpace ℝ (Fin N), (2 * Real.pi * (1 - ρ ^ 2)) ^ (-(N : ℝ) / 2) *
          Real.exp (-‖y - ρ • x‖ ^ 2 / (2 * (1 - ρ ^ 2))) *
          gauge K (∑ α ∈ s, (∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α) := by
    rw [show (∫ y : EuclideanSpace ℝ (Fin N), (2 * Real.pi * (1 - ρ ^ 2)) ^ (-(N : ℝ) / 2) *
          Real.exp (-‖y - ρ • x‖ ^ 2 / (2 * (1 - ρ ^ 2))) *
          gauge K (∑ α ∈ s, (∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α))
        = ∫ y : EuclideanSpace ℝ (Fin N), (2 * Real.pi * (1 - ρ ^ 2)) ^ (-(N : ℝ) / 2) *
            (Real.exp (-‖y - ρ • x‖ ^ 2 / (2 * (1 - ρ ^ 2))) *
              gauge K (∑ α ∈ s, (∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))) • C α))
        from by
          apply integral_congr_ae; filter_upwards with y; ring]
    rw [integral_const_mul]
  rw [hkey]

end Commons.Analysis.GaussianMeasure
