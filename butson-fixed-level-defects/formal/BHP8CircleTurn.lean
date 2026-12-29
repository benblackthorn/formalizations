module

public import BHP8SpinDifference
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Field.UnitBall

import BHP8SpinTurns
import Mathlib.Topology.Constructions
import Mathlib.Analysis.Complex.Norm

public section

/- The same divided identity on Circle needs just a single right
   multiplier c−i s; the minus sign makes Y=Im(z) the skew coordinate. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Round

open Butson.EightMoment.PeakBridge.Spin
  (step co co_step nextX nextY diff split_diag at_zero)

/-- Shift the real part of a unit complex number by one. -/
@[expose] def X (g : Circle) := 1 + (g : ℂ).re
/-- Imaginary coordinate measuring the skew part of the circle displacement. -/
def Y (g : Circle) := (g : ℂ).im
/-- Real coordinate of the circle point, used in the difference identity. -/
def Z (g : Circle) := (g : ℂ).re

theorem Z_cont : Continuous Z := by
  have c : Continuous (fun g : Circle => (g : ℂ)) := continuous_subtypeVal
  exact Complex.continuous_re.comp c

theorem Y_cont : Continuous Y := by
  have c : Continuous (fun g : Circle => (g : ℂ)) := continuous_subtypeVal
  exact Complex.continuous_im.comp c

theorem X_cont : Continuous X := continuous_const.add Z_cont

/-- Circle multiplier with the negative sign on its imaginary step. -/
def value (t : ℝ) : ℂ := ⟨co t, -step t⟩

theorem unit (t : ℝ) : ‖value t‖ = 1 := by
  have h : ‖value t‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, value, Complex.normSq_mk]
    nlinarith only [co_step t]
  have e : (‖value t‖ - 1) * (‖value t‖ + 1) = 0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))

theorem mem (t : ℝ) : value t ∈ Submonoid.unitSphere ℂ := by
  change value t ∈ Metric.sphere (0 : ℂ) 1
  rw [Metric.mem_sphere, dist_zero_right]
  exact unit t

/-- Unit-circle element for right translation in the difference identity. -/
def R (t : ℝ) : Circle := ⟨value t, mem t⟩

theorem moveX (g : Circle) (t : ℝ) :
    X (g * R t) = nextX t (X g) (Y g) (Z g) := by
  have e : (R t : ℂ) = value t := rfl
  unfold X Y Z nextX
  rw [Circle.coe_mul, Complex.mul_re, e]
  change 1 + ((g : ℂ).re * co t - (g : ℂ).im * (-step t)) = _
  unfold co
  ring

theorem moveY (g : Circle) (t : ℝ) :
    Y (g * R t) = nextY t (Y g) (Z g) := by
  have e : (R t : ℂ) = value t := rfl
  unfold Y Z nextY
  rw [Circle.coe_mul, Complex.mul_im, e]
  change (g : ℂ).re * (-step t) + (g : ℂ).im * co t = _
  unfold co
  ring

theorem one_term (n : ℕ) (g : Circle) :
    diff n 0 (X g) (Y g) (Z g) =
    (2*(n:ℝ)+1) * X g ^ n - ((n:ℝ)+1) * X g ^ (n+1) := by
  have e : Y g ^ 2 = (2-X g) * X g := by
    have p := Circle.normSq_coe g
    rw [Complex.normSq_apply] at p
    unfold X Y
    nlinarith only [p]
  have z : Z g = X g - 1 := by unfold X Z; ring
  rw [at_zero, e, z, mul_assoc (2-X g) (X g), split_diag, pow_succ]
  ring

end Butson.EightMoment.PeakBridge.Round
end
