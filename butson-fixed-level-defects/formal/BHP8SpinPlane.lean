module

public import BHP8SpinDifference
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import BHP8SpinContinuity

public section

/- Right translation by each plane move leaves the scalar integral
   invariant. Only nonzero parameters are divided out. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Spin

open MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [ContinuousMul G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    {X Y Z : G → ℝ}

theorem plane_identity (cx : Continuous X) (cy : Continuous Y) (cz : Continuous Z)
    (p : ℝ → G)
    (hx : ∀ g t, X (g * p t) = nextX t (X g) (Y g) (Z g))
    (hy : ∀ g t, Y (g * p t) = nextY t (Y g) (Z g))
    (n : ℕ) :
    (∫ g, diff n 0 (X g) (Y g) (Z g) ∂μ) = 0 := by
  refine at_origin μ (diff_cont cx cy cz n) ?_
  intro t ht
  let f (g : G) := Y g * X g ^ n
  have cf : Continuous f := cy.mul (cx.pow n)
  have cft : Continuous (fun g => f (g * p t)) :=
    cf.comp (continuous_id.mul continuous_const)
  have eq (g : G) : step t * diff n t (X g) (Y g) (Z g) = f (g * p t) - f g := by
    unfold f
    rw [hx, hy, difference]
  refine (mul_eq_zero.mp
    (show step t * (∫ g, diff n t (X g) (Y g) (Z g) ∂μ) = 0 from ?_)).resolve_left
    (step_ne ht)
  rw [← integral_const_mul]
  simp_rw [eq]
  rw [integral_sub (integrable μ cft) (integrable μ cf),
    integral_mul_right_eq_self (μ := μ) f, sub_self]

end Butson.EightMoment.PeakBridge.Spin
end
