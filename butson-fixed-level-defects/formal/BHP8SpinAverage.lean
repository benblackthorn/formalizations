module

public import BHP8SpinSeparated
public import BHP8PeakAngles

import BHP8SpinMoments
import BHP8SpinContinuity

import BHP8RotationCompact

public section

attribute [local instance] BHP8Eighth.Canonical.rotation_compact

/- Exact two-factor integrals by separated polynomial tests. The
   stronger all-continuous SpinLaw is not an input. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Spin

open MeasureTheory
open BHP8.Peak (base rot avg_add rot_scale Regular separable duo duo_product)

private theorem add_rot {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    rot (fun s => f s + g s) = rot f + rot g := by
  unfold rot
  simp_rw [mul_add]
  exact avg_add ((continuous_const.mul continuous_id).mul hf)
    ((continuous_const.mul continuous_id).mul hg)

variable {mSpin : MeasurableSpace SO3}
    [OpensMeasurableSpace SO3] [MeasurableMul SO3]
    (ν : Measure SO3) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

/-- Haar integral formulas for both steps of a two-rotation average. -/
structure Average (F : ℝ → ℝ → ℝ) : Prop where
  /-- Continuity of the inner integrand and of its rotation average. -/
  reg : Regular F
  /-- With first coordinate fixed, the second Haar integral equals the weighted angle mean. -/
  inner (s : ℝ) : (∫ y, F s (spinCoord y) ∂ν) = rot (F s)
  /-- Haar averaging the remaining coordinate yields the iterated rotation average. -/
  outer : (∫ x, rot (F (spinCoord x)) ∂ν) = duo F

theorem avg_term (a : ℝ) (i j : ℕ) : Average ν (term a i j) := by
  let f (s : ℝ) := a * base s ^ i
  let g (t : ℝ) := base t ^ j
  have cf : Continuous f := by unfold f base; fun_prop
  have cg : Continuous g := by unfold g base; fun_prop
  have law (s : ℝ) : rot (term a i j s) = f s * rot g := rot_scale (f s) g
  refine ⟨separable cf cg, ?_, ?_⟩
  · intro s
    rw [law]
    change (∫ y, f s * base (spinCoord y)^j ∂ν) = _
    rw [integral_const_mul, moments]
  · simp_rw [law]
    change (∫ x, a * base (spinCoord x)^i * rot g ∂ν) = duo (fun s t => f s * g t)
    rw [integral_mul_const, integral_const_mul, moments, duo_product]
    exact congrArg (fun b => b * rot g) (rot_scale a (fun s => base s^i)).symm

omit [MeasurableMul SO3] [ν.IsMulRightInvariant] in
theorem avg_sum {F H : ℝ → ℝ → ℝ} (f : Average ν F) (h : Average ν H) :
    Average ν (fun s t => F s t + H s t) := by
  have e (s : ℝ) : rot (fun t => F s t + H s t) = rot (F s) + rot (H s) :=
    add_rot (f.reg.inner s) (h.reg.inner s)
  have c : Continuous (fun s => rot (fun t => F s t + H s t)) := by
    simp_rw [e]
    exact f.reg.outer.add h.reg.outer
  refine ⟨⟨fun s => (f.reg.inner s).add (h.reg.inner s), c⟩, ?_, ?_⟩
  · intro s
    have a : Integrable (fun x => F s (spinCoord x)) ν :=
      integrable ν ((f.reg.inner s).comp spinCoord_cont)
    have b : Integrable (fun x => H s (spinCoord x)) ν :=
      integrable ν ((h.reg.inner s).comp spinCoord_cont)
    rw [integral_add a b, f.inner, h.inner, e]
  · unfold duo
    simp_rw [e]
    have a : Integrable (fun x => rot (F (spinCoord x))) ν :=
      integrable ν (f.reg.outer.comp spinCoord_cont)
    have b : Integrable (fun x => rot (H (spinCoord x))) ν :=
      integrable ν (h.reg.outer.comp spinCoord_cont)
    rw [integral_add a b, f.outer, h.outer,
      add_rot f.reg.outer h.reg.outer]; rfl

theorem avg_of_separated {F : ℝ → ℝ → ℝ} (p : Separated F) : Average ν F := by
  induction p with
  | single a i j => exact avg_term ν a i j
  | add _ _ u v => exact avg_sum ν u v

theorem two_used (k : Fin 4) (r : ℕ) :
    (∫ x, ∫ y, spinKernel k (spinCoord x) (spinCoord y)^r ∂ν ∂ν) = spinValue r k := by
  let F := fun s t => spinKernel k s t ^ r
  have m : Average ν F := avg_of_separated ν ((Separated.kernel k).pow r)
  change (∫ x, ∫ y, F (spinCoord x) (spinCoord y) ∂ν ∂ν) = duo F
  simp_rw [m.inner]
  exact m.outer

end Butson.EightMoment.PeakBridge.Spin
end
