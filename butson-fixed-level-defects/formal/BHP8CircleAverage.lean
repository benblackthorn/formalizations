module

public import BHP8SpinSeparated
public import BHP8PeakAngles

import BHP8CircleMoments
import BHP8SpinContinuity

public section

/- Reuse the same separated polynomial calculus at second coordinate
   zero, where the second power basis element is always one. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Round

open MeasureTheory
open BHP8.Peak (base avg avg_add avg_scale cap other)
open Butson.EightMoment.PeakBridge.Spin (Separated term integrable)

variable {mCircle : MeasurableSpace Circle} [OpensMeasurableSpace Circle] [MeasurableMul Circle]
    (ν : Measure Circle) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

theorem test {F : ℝ → ℝ → ℝ} (h : Separated F) :
    Continuous (fun s => F s 0) ∧
    (∫ g, F (circleCoord g) 0 ∂ν) = avg (fun s => F s 0) := by
  induction h with
  | single a i j =>
    have e (s : ℝ) : term a i j s 0 = a * base s ^ i := by
      simp [term, base]
    simp_rw [e]
    refine ⟨by unfold base; fun_prop, ?_⟩
    rw [integral_const_mul, moments, avg_scale]
  | @add f g _ _ u v =>
    refine ⟨u.1.add v.1, ?_⟩
    have a : Integrable (fun x => f (circleCoord x) 0) ν :=
      integrable ν (u.1.comp circleCoord_cont)
    have b : Integrable (fun x => g (circleCoord x) 0) ν :=
      integrable ν (v.1.comp circleCoord_cont)
    rw [integral_add a b, u.2, v.2, avg_add u.1 v.1]

theorem one_used (k : Fin 4) (r : ℕ) :
    (∫ z, circleKernel k (circleCoord z) ^ r ∂ν) = circleValue r k := by
  let a : ℝ := if k = 0 then 2/3 else 1/9
  have e : circleKernel k = fun s => a + (1/3) * base s := by
    funext s
    by_cases h : k = 0 <;>
      simp [a, circleKernel, h, base, cap, other] <;> ring
  unfold circleValue
  rw [e]
  simpa only [zero_mul, add_zero] using (test ν ((Separated.affine a (1/3) 0).pow r)).2

end Butson.EightMoment.PeakBridge.Round
end
