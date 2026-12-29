module

public import BHKarlssonPhases


public section

noncomputable section

namespace BHKarlsson

open Filter
open scoped Topology ComplexConjugate

/-- The freely chosen horizontal phase, parametrized through 1. -/
@[expose] def spin (t : ℝ) : ℂ :=
  ⟨(1-t^2)/(1+t^2), 2*t/(1+t^2)⟩

theorem spin_phase (t : ℝ) : Phase (spin t) := by
  unfold Phase
  have h : 1 + t^2 ≠ 0 := by positivity
  apply Complex.ext <;> simp [spin, Complex.mul_re, Complex.mul_im] <;> field_simp <;> ring

theorem spin_zero : spin 0 = 1 := by
  apply Complex.ext <;> simp [spin]

theorem spin_inverse (t : ℝ) : (spin t).im / (1 + (spin t).re) = t := by
  have h : 1 + t^2 ≠ 0 := by positivity
  have e : 1 + (spin t).re = 2 / (1+t^2) := by
    simp only [spin]
    field_simp
    ring
  rw [e]
  simp only [spin]
  field_simp

private theorem analytic_mk {a b : Point → ℝ} (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0) :
    AnalyticAt ℝ (fun t => (⟨a t, b t⟩ : ℂ)) 0 := by
  have e : (fun t => (⟨a t, b t⟩ : ℂ)) = fun t => (a t : ℂ) + (b t : ℂ) * Complex.I :=
    funext fun t => (Complex.re_add_im (⟨a t,b t⟩ : ℂ)).symm
  rw [e]
  exact (analytic_real ha).add ((analytic_real hb).mul analyticAt_const)

theorem analytic_axis (i : Fin 3) : AnalyticAt ℝ (fun t : Point => t i) 0 :=
  (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).analyticAt 0

theorem analytic_spin : AnalyticAt ℝ (fun t : Point => spin (t 0)) 0 := by
  have h := analytic_axis 0
  have d : AnalyticAt ℝ (fun t : Point => 1 + (t 0)^2) 0 :=
    analyticAt_const.add (h.pow 2)
  have ne : 1 + ((0 : Point) 0)^2 ≠ 0 := by simp
  exact analytic_mk ((analyticAt_const.sub (h.pow 2)).div d ne)
    ((analyticAt_const.mul h).div d ne)

/-- The squared third coordinate of the ellipsoid. -/
@[expose] def radicand (t : Point) := (6 - (1+t 1)^2 - (1+t 2)^2) / 2

/-- Choose the local sign to agree with the labelled seed. -/
@[expose] def radius (c : Bool) (t : Point) :=
  if c then -Real.sqrt (radicand t) else Real.sqrt (radicand t)

theorem radicand_zero : radicand 0 = 2 := by norm_num [radicand]

theorem radius_zero (c : Bool) : radius c 0 = pole c := by simp [radius, pole, radicand_zero]

private theorem analytic_radicand : AnalyticAt ℝ radicand 0 :=
  ((analyticAt_const.sub ((analyticAt_const.add (analytic_axis 1)).pow 2)).sub
    ((analyticAt_const.add (analytic_axis 2)).pow 2)).div_const

theorem radius_law (c : Bool) :
    ∀ᶠ t in 𝓝 (0 : Point), 2*(radius c t)^2 + (1+t 1)^2 + (1+t 2)^2 = 6 := by
  have pos : 0 < radicand 0 := by rw [radicand_zero]; norm_num
  filter_upwards [analytic_radicand.continuousAt.eventually (lt_mem_nhds pos)] with t ht
  have e : (radius c t)^2 = radicand t := by
    cases c <;> simp [radius, Real.sq_sqrt (le_of_lt ht)]
  rw [e, radicand]
  ring

private theorem radius_analytic (c : Bool) : AnalyticAt ℝ (radius c) 0 := by
  have h := analytic_sqrt analytic_radicand (by rw [radicand_zero]; norm_num)
  cases c
  · exact h
  · exact h.neg

/-- The two freely varying real projections and the circle parameter. -/
@[expose] def params (c : Bool) (t : Point) :=
  fill (entry (radius c t) (1+t 1)) (entry (-radius c t) (1+t 2)) (spin (t 0))
    (anchor (pole c))

theorem params_zero (c : Bool) : params c 0 = initial (pole c) := by
  simp only [params, radius_zero, Pi.zero_apply, add_zero, spin_zero, fill_initial (pole_sq c)]

theorem first_analytic (c : Bool) : AnalyticAt ℝ (fun t => (params c t).a) 0 :=
  analytic_mk (((radius_analytic c).sub analyticAt_const).div_const)
    ((analyticAt_const.add (analytic_axis 1)).div_const)

theorem second_analytic (c : Bool) : AnalyticAt ℝ (fun t => (params c t).b) 0 :=
  analytic_mk (((radius_analytic c).neg.sub analyticAt_const).div_const)
    ((analyticAt_const.add (analytic_axis 2)).div_const)

end BHKarlsson
end
