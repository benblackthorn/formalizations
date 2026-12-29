module

public import BHP8SpinAxes

import BHP8SpinPlane
import BHP8SpinTurns
import BHP8SpinContinuity

import BHP8RotationCompact

public section

attribute [local instance] BHP8Eighth.Canonical.rotation_compact

/- A polynomial test on the real determinant-one group. All three
   translations are by explicit SO(3) elements, at the same measure. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Spin

open MeasureTheory
open BHP8.Peak (base rot rotWt rot_base evenWt)

variable {mSpin : MeasurableSpace SO3}
    [OpensMeasurableSpace SO3] [MeasurableMul SO3]
    (ν : Measure SO3) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

theorem recurrence (n : ℕ) :
    ((n : ℝ)+2) * (∫ g, X g ^ (n+1) ∂ν) =
      (4*(n : ℝ)+2) * (∫ g, X g ^ n ∂ν) := by
  let F (i j : Fin 3) (g : SO3) := diff n 0 (X g) (Y i j g) (Z i j g)
  have cf (i j : Fin 3) : Continuous (F i j) :=
    (diff_cont X_cont (Y_cont i j) (Z_cont i j) n).comp
      (continuous_const.prodMk continuous_id)
  have hf (i j : Fin 3) : Integrable (F i j) ν := integrable ν (cf i j)
  have a : (∫ g, F 0 1 g ∂ν) = 0 :=
    plane_identity ν X_cont (Y_cont 0 1) (Z_cont 0 1) R01
      (fun g t => (move01 g t).1) (fun g t => (move01 g t).2) n
  have b : (∫ g, F 0 2 g ∂ν) = 0 :=
    plane_identity ν X_cont (Y_cont 0 2) (Z_cont 0 2) R02
      (fun g t => (move02 g t).1) (fun g t => (move02 g t).2) n
  have c : (∫ g, F 1 2 g ∂ν) = 0 :=
    plane_identity ν X_cont (Y_cont 1 2) (Z_cont 1 2) R12
      (fun g t => (move12 g t).1) (fun g t => (move12 g t).2) n
  have h : (∫ g, F 0 1 g + F 0 2 g + F 1 2 g ∂ν) = 0 := by
    have two : Integrable (fun g => F 0 1 g + F 0 2 g) ν := (hf 0 1).add (hf 0 2)
    rw [integral_add two (hf 1 2), integral_add (hf 0 1) (hf 0 2),
      a, b, c, zero_add, zero_add]
  have e (g : SO3) : F 0 1 g + F 0 2 g + F 1 2 g =
      (4*(n:ℝ)+2) * X g ^ n - ((n:ℝ)+2) * X g ^ (n+1) :=
    three_terms n _ _ _ _ _ _ _ (sum_skew g) (sum_diag g)
  simp_rw [e] at h
  rw [integral_sub (integrable ν (f := fun g => (4*(n:ℝ)+2)*X g^n)
    (continuous_const.mul (X_cont.pow n)))
    (integrable ν (f := fun g => ((n:ℝ)+2)*X g^(n+1)) (continuous_const.mul (X_cont.pow (n+1)))),
    integral_const_mul, integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

private theorem weight_step (n : ℕ) :
    ((n : ℝ)+2) * (4^(n+1) * rotWt (n+1)) =
      (4*(n:ℝ)+2) * (4^n * rotWt n) := by
  unfold rotWt
  rw [BHP8.Peak.step, Nat.cast_succ, pow_succ]
  field_simp; ring

theorem raw (n : ℕ) : (∫ g, X g ^ n ∂ν) = 4^n * rotWt n := by
  induction n with
  | zero => simp [integral_const, rotWt, evenWt]
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : (n : ℝ)+2 ≠ 0)
    rw [recurrence, ih, weight_step]

theorem moments (n : ℕ) :
    (∫ g, base (spinCoord g) ^ n ∂ν) = rot (fun s => base s ^ n) := by
  have e (g : SO3) : base (spinCoord g) = X g / 4 := by
    unfold base spinCoord X
    ring
  simp_rw [e, div_pow]
  rw [integral_div, raw, rot_base]
  field_simp

end Butson.EightMoment.PeakBridge.Spin
end
