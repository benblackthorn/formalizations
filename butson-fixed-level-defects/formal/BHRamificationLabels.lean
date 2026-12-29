module

public import BHRamificationAnalytic

import BHRamificationCubic
import BHRamificationImplicit
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

public section

noncomputable section

namespace BHRamification

open BHWholeGerm (Point)
open Filter
open scoped Topology ComplexConjugate

variable {Z : Point → Quad} {u : Point → ℂ} {x : Triple}

private theorem analytic_cubic (h : AnalyticAt ℝ Z 0) (e : AnalyticAt ℝ u 0) (a : ℂ) :
    AnalyticAt ℝ (fun p : Point × ℂ => cubic (Z p.1) (u p.1) p.2) (0,a) := by
  have proj := (ContinuousLinearMap.fst ℝ Point ℂ).analyticAt (0,a)
  have y := (ContinuousLinearMap.snd ℝ Point ℂ).analyticAt (0,a)
  have c := analytic_s.comp (h.comp_of_eq proj rfl)
  have v := e.comp_of_eq proj rfl
  exact (((y.pow 3).sub (c.mul (y.pow 2))).add ((v.mul (BHKarlsson.analytic_conj c)).mul y)).sub v

/-- Label each simple root analytically. The product itself may be ramified
over the corner, but the partial derivative in each cubic root is invertible. -/
theorem local_labels (h : AnalyticAt ℝ Z 0) (e : AnalyticAt ℝ u 0)
    (seed : SideTests (Z 0) (u 0) x) :
    ∃ X : Point → Triple, X 0 = x ∧ AnalyticAt ℝ X 0 ∧
      ∀ᶠ v in 𝓝 0, ∀ j, cubic (Z v) (u v) (X v j) = 0 := by
  have roots := seed.2.2.2.2.1
  have distinct := labels_distinct seed.2.2.2.2.2.2
  have each (j : Fin 3) : ∃ y : Point → ℂ, y 0 = x j ∧ AnalyticAt ℝ y 0 ∧
      ∀ᶠ v in 𝓝 0, cubic (Z v) (u v) (y v) = 0 := by
    obtain ⟨d,hd,ne⟩ := simple_root distinct roots j
    exact implicit_root (analytic_cubic h e (x j)) (roots j) hd ne
  choose y zero A eq using each
  exact ⟨fun v j => y j v, funext zero, AnalyticAt.pi A, eventually_all.mpr eq⟩

/-- Both denominators in the affine matching remain regular at the seed. -/
theorem analytic_vertical (h : AnalyticAt ℝ Z 0) (e : AnalyticAt ℝ u 0)
    (a : Torus (Z 0)) (dh : delta (Z 0) ≠ 0) (ch : c6 (Z 0) ≠ 0)
    (cv : c6 (tr (Z 0)) ≠ 0) : AnalyticAt ℝ (fun v => vertical (Z v) (u v)) 0 := by
  have v := analytic_tr.comp h
  have d := (analytic_delta a).comp h
  have d' := (analytic_delta a.transpose).comp_of_eq v rfl
  have c := (analytic_c6 a).comp h
  have c' := (analytic_c6 a.transpose).comp_of_eq v rfl
  have k := (d'.mul c).div (d.mul c') (mul_ne_zero dh cv)
  exact (((analytic_U a.transpose cv).comp_of_eq v rfl).sub
    (k.mul ((analyticAt_const.mul e).sub ((analytic_U a ch).comp h)))).div_const

end BHRamification
end
