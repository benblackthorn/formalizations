module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Analytic.Constructions

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.CauchyIntegral

public section

noncomputable section

namespace BHKarlsson

open Filter
open scoped Topology ComplexConjugate

/-- The square root branch taking the value a at a². -/
@[expose] def branch (a z : ℂ) : ℂ := a * Complex.exp (Complex.log (z / a^2) / 2)

theorem branch_origin {a : ℂ} (ha : a ≠ 0) : branch a (a^2) = a := by
  simp [branch, pow_ne_zero 2 ha]

theorem branch_sq {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) : branch a z ^ 2 = z := by
  unfold branch
  rw [mul_pow, pow_two (Complex.exp _), ← Complex.exp_add, add_halves,
    Complex.exp_log (div_ne_zero hz (pow_ne_zero 2 ha))]
  exact mul_div_cancel₀ z (pow_ne_zero 2 ha)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : E}

theorem analytic_conj {f : E → ℂ} (hf : AnalyticAt ℝ f s) :
    AnalyticAt ℝ (fun t => conj (f t)) s :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt (f s)).comp hf

theorem analytic_real {f : E → ℝ} (hf : AnalyticAt ℝ f s) :
    AnalyticAt ℝ (fun t => (f t : ℂ)) s :=
  (Complex.ofRealCLM.analyticAt (f s)).comp hf

private theorem analytic_half {f : E → ℂ} (hf : AnalyticAt ℝ f s)
    (h : f s ∈ Complex.slitPlane) :
    AnalyticAt ℝ (fun t => Complex.exp (Complex.log (f t) / 2)) s := by
  have log : AnalyticAt ℂ Complex.log (f s) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [Complex.isOpen_slitPlane.eventually_mem h] with z hz
    exact Complex.differentiableAt_log hz
  have full := (log.div_const (c := 2)).cexp'
  exact full.restrictScalars.comp hf

theorem analytic_branch {f : E → ℂ} (hf : AnalyticAt ℝ f s) {a : ℂ} (ha : a ≠ 0)
    (e : f s = a ^ 2) : AnalyticAt ℝ (fun t => branch a (f t)) s := by
  have half := analytic_half (hf.div_const (c := a^2)) (by simp [e, pow_ne_zero 2 ha])
  exact analyticAt_const.mul half

theorem analytic_sqrt {f : E → ℝ} (hf : AnalyticAt ℝ f s) (pos : 0 < f s) :
    AnalyticAt ℝ (fun t => Real.sqrt (f t)) s := by
  have half := analytic_half (analytic_real hf) (Complex.ofReal_mem_slitPlane.mpr pos)
  apply ((Complex.reCLM.analyticAt _).comp half).congr
  filter_upwards [hf.continuousAt.eventually_ne pos.ne'] with z hz
  change (Complex.exp (Complex.log (f z : ℂ) / 2)).re = _
  rw [Real.sqrt_eq_rpow, Real.rpow_def, Complex.cpow_def, ite_eq_right (by simpa using hz)]
  push_cast
  rw [mul_one_div]

end BHKarlsson
end
