module

public import BHC5Dilation
public import BHC5HaarPieces
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Restrict

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

public section

/-! Pass from ONE measure statement for a ball to every signed moment
on that ball. j is a nonnegative density relative to Euclidean volume,
not a density up to an unspecified normalizing multiple. -/

noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace Butson.SheetMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι] {D : Type*} [Group D] [MeasurableSpace D]

omit [Group D] in
theorem chart_pushforward {ν : Measure D} {a : D → ℂ} (ma : Measurable a)
    (U : V → Matrix ι ι ℂ) {j : V → ℝ≥0} (mj : Measurable j)
    {ψ : V → D} (mp : Measurable ψ) {ρ : ℝ} {Ω : Set D} (mΩ : MeasurableSet Ω)
    (trace : ∀ y ∈ Metric.ball (0 : V) ρ, a (ψ y) = meanTrace (U y))
    (push : Measure.map ψ
      (((volume : Measure V).restrict (Metric.ball 0 ρ)).withDensity
        (fun y => (j y : ℝ≥0∞))) = ν.restrict Ω) (r : ℕ) :
    average ν (Ω.indicator (seedPower a r)) =
      ∫ y : V, chartDensity U (fun x => (j x : ℝ)) ρ r y := by
  let B := Metric.ball (0 : V) ρ
  have mb : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have mpow : Measurable (seedPower a r) := ma.pow_const r
  have eq : chartDensity U (fun x => (j x : ℝ)) ρ r =
      B.indicator (fun y => (j y : ℝ) • meanTrace (U y) ^ r) := by
    funext y
    by_cases hy : y ∈ B
    · simp only [chartDensity, B, Set.indicator, ite_eq_left (show y ∈ Metric.ball 0 ρ from hy),
        Algebra.smul_def]
      rfl
    · simp only [chartDensity, B, Set.indicator, ite_eq_right (show y ∉ Metric.ball 0 ρ from hy),
        Complex.ofReal_zero, zero_mul]
  rw [average_eq_integral]
  rw [integral_indicator mΩ, ← push, integral_map mp.aemeasurable mpow.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul mj, eq, integral_indicator mb]
  apply setIntegral_congr_fun mb
  intro y hy
  change (j y : ℝ) • (a (ψ y)) ^ r = (j y : ℝ) • meanTrace (U y) ^ r
  rw [trace y hy]

end Butson.SheetMeasure
end
