module

public import BHRamificationLiftStatement

import BHRamificationPhases
import BHRamificationReciprocal
import BHRamificationImplicit
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

public section

noncomputable section

namespace BHRamification

open BHWholeGerm (Point)
open Filter
open scoped Topology

theorem leading_near (h : seedTests) : ∀ᶠ z in 𝓝 z0, c6 z ≠ 0 :=
  (analytic_c6 seed_torus).continuousAt.eventually_ne (horizontal h).2.2.2.1

private theorem lam_deriv (h : seedTests) (d : derivativeTest) :
    ∃ b : ℝ, HasDerivAt (fun a => lam (phases 0 a)) b 0 ∧ b ≠ 0 := by
  have p : AnalyticAt ℝ (fun a : ℝ => phases 0 a) 0 :=
    analytic_phases analyticAt_const analyticAt_id
  have g := ((analytic_lam h).comp_of_eq p phases_zero).hasStrictDerivAt.hasDerivAt
  refine ⟨_,g,?_⟩
  have near : ∀ᶠ a in 𝓝 (0 : ℝ), c6 (phases 0 a) ≠ 0 := by
    have t := p.continuousAt.tendsto
    simp only [phases_zero] at t
    exact t.eventually (leading_near h)
  have eq : (fun a => (lam (phases 0 a)) ^ 2 - 4) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => (omega ![z0 0,z0 1,z0 2,-turn a]).re) := by
    filter_upwards [near] with a ha
    rw [← phases_axis, omega_lam ha, Complex.ofReal_re]
  have value := ((g.pow 2).sub_const 4).unique (d.congr_of_eventuallyEq eq)
  intro zero
  rw [zero, mul_zero] at value
  have pos : 0 < 34 + 24 * Real.sqrt 2 := by positivity
  exact pos.ne value

private theorem solve_angle (h : seedTests) (d : derivativeTest) :
    ∃ θ : Point → ℝ, θ 0 = 0 ∧ AnalyticAt ℝ θ 0 ∧
      ∀ᶠ v in 𝓝 0, lam (phases v (θ v)) = 2 * Real.cos (v 3) := by
  let f : Point × ℝ → ℝ := fun p => lam (phases p.1 p.2) - 2 * Real.cos (p.1 3)
  have v := (ContinuousLinearMap.fst ℝ Point ℝ).analyticAt (0,0)
  have a := (ContinuousLinearMap.snd ℝ Point ℝ).analyticAt (0,0)
  have ev : AnalyticAt ℝ (fun p : Point × ℝ => p.1 3) (0,0) := (axis 3).comp v
  have af : AnalyticAt ℝ f (0,0) :=
    ((analytic_lam h).comp_of_eq (analytic_phases v a) phases_zero).sub
      (analyticAt_const.mul (Real.analyticAt_cos.comp ev))
  have z : f (0,0) = 0 := by simp [f, phases_zero, lam_at_seed h]
  obtain ⟨b,db,ne⟩ := lam_deriv h d
  have df : HasDerivAt (fun y => f (0,y)) b 0 := db.sub_const (2 * Real.cos ((0 : Point) 3))
  obtain ⟨θ,e,A,eq⟩ := implicit_root af z df ne
  exact ⟨θ,e,A,eq.mono fun _ H => sub_eq_zero.mp H⟩

/-- Solve for the fourth angle across both sides of the coalesced product sheet. -/
theorem lift (h : seedTests) (d : derivativeTest) : ∃ θ, Lift θ := by
  obtain ⟨θ,e,A,eq⟩ := solve_angle h d
  refine ⟨θ,e,A,?_⟩
  have p : AnalyticAt ℝ (fun v => phases v (θ v)) 0 := analytic_phases analyticAt_id A
  have near : ∀ᶠ v in 𝓝 0, c6 (phases v (θ v)) ≠ 0 := by
    have t := p.continuousAt.tendsto
    simp only [e, phases_zero] at t
    exact t.eventually (leading_near h)
  filter_upwards [near, eq] with v h1 h2
  refine ⟨torus_phases v _, w_sq h1, lam_real h1, h2, product_equation h1 h2, ?_⟩
  rw [omega_lam h1, h2]
  exact congrArg Complex.ofReal (by nlinarith [Real.sin_sq_add_cos_sq (v 3)])

end BHRamification
end
