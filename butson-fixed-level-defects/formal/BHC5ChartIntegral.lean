module

public import BHC5TraceQuadratic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

import BHC5PeakVelocity
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

/-! Signed local integral in curvature-orthogonal coordinates. J r includes
the rescaled chart cutoff but not the already cancelled radial r^(-d/2).
Chart construction, its change of variables and global localization are
not supplied by this result. No exponential parametrization is required. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace Butson.SheetMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Rescaled local integrand for the ordinary normalized trace moment. -/
@[expose] def chartTerm (U : V → Matrix ι ι ℂ) (t : ℕ → ℝ) (J : ℕ → V → ℝ)
    (r : ℕ) (x : V) : ℂ := (J r x : ℂ) * meanTrace (U (t r • x)) ^ r

private theorem gauss_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : V => Real.exp (-a * ‖x‖ ^ 2)) := by
  by_contra no
  have pos : 0 < ∫ x : V, Real.exp (-a * ‖x‖ ^ 2) := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
    exact Real.rpow_pos_of_pos (div_pos Real.pi_pos ha) _
  exact (ne_of_gt pos) (integral_undef no)

theorem chart_signed_limit (U X : V → Matrix ι ι ℂ) (base : U 0 = 1)
    (velocity : ∀ x : V, Tendsto (fun s : ℝ =>
      (s : ℂ)⁻¹ • (U (s • x) - U ((0 : ℝ) • x))) (𝓝[≠] (0 : ℝ)) (𝓝 (X x)))
    (unitary : ∀ x : V, ∀ᶠ s in 𝓝[≠] (0 : ℝ), U (s • x) * (U (s • x)).conjTranspose = 1)
    (detone : ∀ x : V, ∀ᶠ s in 𝓝[≠] (0 : ℝ), (U (s • x)).det = 1)
    {b : ℝ} (hb : 0 < b) (iso : ∀ x, curvature (X x) = b * ‖x‖ ^ 2)
    (t : ℕ → ℝ) (shrink : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (scale : ∀ᶠ (r : ℕ) in atTop, (r : ℝ) * (t r) ^ 2 = 1)
    (J : ℕ → V → ℝ) {j a M : ℝ} (hj : 0 < j) (ha : 0 < a) (hm : 0 ≤ M)
    (jac : ∀ᵐ x ∂(volume : Measure V), Tendsto (fun r => J r x) atTop (𝓝 j))
    (meas : ∀ᶠ r in atTop, AEStronglyMeasurable (chartTerm U t J r) volume)
    (control : ∀ᶠ r in atTop, ∀ᵐ x ∂(volume : Measure V), ‖J r x‖ ≤ M ∧
      (J r x ≠ 0 → ‖meanTrace (U (t r • x)) ^ r‖ ≤ Real.exp (-a * ‖x‖ ^ 2))) :
    Tendsto (fun r => ∫ x : V, chartTerm U t J r x) atTop
      (𝓝 ((j * (Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ)) ∧
      0 < j * (Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) := by
  have limit : ∀ᵐ x ∂(volume : Measure V),
      Tendsto (fun r => chartTerm U t J r x) atTop
        (𝓝 ((j : ℂ) * (Real.exp (-b * ‖x‖ ^ 2) : ℂ))) := by
    apply jac.mono
    intro x hx
    have hp := (peak_velocity (fun s : ℝ => U (s • x)) (X x)
      (show U ((0 : ℝ) • x) = 1 by rw [zero_smul, base])
      (velocity x) (unitary x) (detone x) t shrink scale).2.1
    rw [iso x, ← neg_mul] at hp
    exact ((Complex.continuous_ofReal.tendsto j).comp hx).mul hp
  have bound : ∀ᶠ r in atTop, ∀ᵐ x ∂(volume : Measure V),
      ‖chartTerm U t J r x‖ ≤ M * Real.exp (-a * ‖x‖ ^ 2) := by
    apply control.mono
    intro r hr
    apply hr.mono
    intro x hx
    rw [chartTerm, Complex.norm_mul, Complex.norm_real]
    by_cases zero : J r x = 0
    · rw [zero, norm_zero, zero_mul]
      exact mul_nonneg hm (Real.exp_pos _).le
    · exact mul_le_mul hx.1 (hx.2 zero) (norm_nonneg _) hm
  have lim := tendsto_integral_filter_of_dominated_convergence
    (f := fun x : V => (j : ℂ) * (Real.exp (-b * ‖x‖ ^ 2) : ℂ))
    (fun x : V => M * Real.exp (-a * ‖x‖ ^ 2)) meas bound
    ((gauss_integrable (V := V) ha).const_mul M) limit
  rw [integral_const_mul, integral_complex_ofReal,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb, ← Complex.ofReal_mul] at lim
  exact ⟨lim, mul_pos hj (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _)⟩

end Butson.SheetMeasure
end
