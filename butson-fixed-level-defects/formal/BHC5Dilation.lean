module

public import BHC5RadialLimit
public import BHC5GaugeLimit
public import Mathlib.Topology.NhdsWithin

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

public section

/-! Euclidean dilation only. In particular, the normalization multiplying
the original moment is r^(d/2), not its reciprocal. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace Butson.SheetMeasure

theorem dilation_factor (d r : ℕ) (hr : 0 < r) {s : ℝ} (scale : (r : ℝ) * s ^ 2 = 1) :
    |(s ^ d)⁻¹| = weight d r := by
  have realpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have nz : s ^ 2 ≠ 0 := by
    intro z
    rw [z, mul_zero] at scale
    exact zero_ne_one scale
  have inv : (s ^ 2)⁻¹ = (r : ℝ) := by
    calc
      _ = ((r : ℝ) * s ^ 2) * (s ^ 2)⁻¹ := by rw [scale, one_mul]
      _ = _ := by rw [mul_assoc, mul_inv_cancel₀ nz, mul_one]
  have l2 : |(s ^ d)⁻¹| ^ 2 = (r : ℝ) ^ d := by
    rw [sq_abs, inv_pow, ← pow_mul, Nat.mul_comm d 2, pow_mul, ← inv_pow, inv]
  have r2 : weight d r ^ 2 = (r : ℝ) ^ d := by
    rw [weight, pow_two, ← Real.rpow_add realpos, add_halves, Real.rpow_natCast]
  have hl := abs_nonneg ((s ^ d)⁻¹)
  have hr' := weight_nonneg d r
  have sq : |(s ^ d)⁻¹| ^ 2 = weight d r ^ 2 := l2.trans r2.symm
  rcases lt_trichotomy (|(s ^ d)⁻¹|) (weight d r) with h | h | h
  · nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos hl (hl.trans_lt h))]
  · exact h
  · nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos hr' (hr'.trans_lt h))]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]

/-- Chart density times the ordinary normalized trace power, restricted to the chosen ball. -/
@[expose] def chartDensity (U : V → Matrix ι ι ℂ) (J : V → ℝ) (ρ : ℝ) (r : ℕ) (y : V) : ℂ :=
  Complex.ofReal ((Metric.ball (0 : V) ρ).indicator J y) * meanTrace (U y) ^ r

theorem unscale_ball (U : V → Matrix ι ι ℂ) (J : V → ℝ) (ρ : ℝ) (t : ℕ → ℝ)
    (r : ℕ) (hr : 0 < r) (scale : (r : ℝ) * (t r) ^ 2 = 1) :
    (∫ x : V, chartTerm U t (radialCut J ρ t) r x) =
      weight (Module.finrank ℝ V) r • ∫ y : V, chartDensity U J ρ r y := by
  have h := Measure.integral_comp_smul (volume : Measure V) (chartDensity U J ρ r) (t r)
  rw [dilation_factor _ _ hr scale] at h
  exact h

/-- Spatial scale for the Gaussian limit at moment order `r`. -/
def radialTime (r : ℕ) : ℝ := Real.sqrt ((r : ℝ)⁻¹)

theorem radialTime_scale (r : ℕ) (hr : 0 < r) :
    (r : ℝ) * (radialTime r) ^ 2 = 1 := by
  have nz : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
  rw [radialTime, Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg r)), mul_inv_cancel₀ nz]

theorem radialTime_shrinks : Tendsto radialTime atTop (𝓝[≠] (0 : ℝ)) := by
  have small : Tendsto (fun r : ℕ => (r : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have lim := (Real.continuous_sqrt.tendsto 0).comp small
    rw [Real.sqrt_zero] at lim
    exact lim
  · apply (eventually_ge_atTop (1 : ℕ)).mono
    intro r hr
    change radialTime r ≠ 0
    intro z
    have e := radialTime_scale r hr
    rw [z, pow_two, zero_mul, mul_zero] at e
    exact zero_ne_one e

theorem unscale_limit (U : V → Matrix ι ι ℂ) (J : V → ℝ) (ρ : ℝ) {z : ℂ}
    (h : Tendsto (fun r => ∫ x : V, chartTerm U radialTime
      (radialCut J ρ radialTime) r x) atTop (𝓝 z)) :
    Tendsto (fun r => weight (Module.finrank ℝ V) r • ∫ y : V, chartDensity U J ρ r y)
      atTop (𝓝 z) := by
  exact h.congr' ((eventually_ge_atTop (1 : ℕ)).mono (fun r hr =>
    unscale_ball U J ρ radialTime r hr (radialTime_scale r hr)))

end Butson.SheetMeasure
end
