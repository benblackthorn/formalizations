module

public import BHP8CircleTurn
public import BHP8PeakAngles

import BHP8SpinPlane
import BHP8SpinContinuity

public section

/- Right-invariant probability moments on the unit circle. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Round

open MeasureTheory
open BHP8.Peak (base avg evenWt avg_base)
open Butson.EightMoment.PeakBridge.Spin (integrable plane_identity)

variable {mCircle : MeasurableSpace Circle} [OpensMeasurableSpace Circle] [MeasurableMul Circle]
    (ν : Measure Circle) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

theorem recurrence (n : ℕ) :
    ((n : ℝ)+1) * (∫ g, X g ^ (n+1) ∂ν) =
      (2*(n : ℝ)+1) * (∫ g, X g ^ n ∂ν) := by
  have h := plane_identity ν X_cont Y_cont Z_cont R moveX moveY n
  simp_rw [one_term] at h
  have a : Integrable (fun g => (2*(n:ℝ)+1) * X g ^ n) ν :=
    integrable ν (continuous_const.mul (X_cont.pow n))
  have b : Integrable (fun g => ((n:ℝ)+1) * X g ^ (n+1)) ν :=
    integrable ν (continuous_const.mul (X_cont.pow (n+1)))
  rw [integral_sub a b, integral_const_mul, integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

private theorem weight_step (n : ℕ) :
    ((n : ℝ)+1) * (2^(n+1) * evenWt (n+1)) =
      (2*(n:ℝ)+1) * (2^n * evenWt n) := by
  rw [BHP8.Peak.step, pow_succ]
  field_simp

theorem raw (n : ℕ) : (∫ g, X g ^ n ∂ν) = 2^n * evenWt n := by
  induction n with
  | zero => simp [integral_const, evenWt]
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : (n : ℝ)+1 ≠ 0)
    rw [recurrence, ih, weight_step]

theorem moments (n : ℕ) :
    (∫ g, base (circleCoord g) ^ n ∂ν) = avg (fun s => base s ^ n) := by
  have e (g : Circle) : base (circleCoord g) = X g / 2 := by
    unfold base circleCoord X
    ring
  simp_rw [e, div_pow]
  rw [integral_div, raw, avg_base]
  field_simp

end Butson.EightMoment.PeakBridge.Round
end
