module

public import BHKarlssonStatement

import BHKarlssonOrigin
import BHKarlssonAssembly
import BHKarlssonSmooth
import BHKarlssonLocal
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr

public section

noncomputable section

namespace BHKarlsson

open Filter
open BHPrintedPair.P8 (base)
open scoped Topology Matrix

/-- The two local parametrizations with the original row and column labels. -/
def family (c : Bool) (t : Point) : Seed := assemble c (params c t)

theorem family_zero (c : Bool) : family c 0 = base := by
  rw [family, params_zero, at_origin]

theorem family_analytic (c : Bool) : AnalyticAt ℝ (family c) 0 :=
  regular_assemble c (first_analytic c) (second_analytic c) (x_analytic c)
    (u_analytic c) (y_analytic c) (v_analytic c)

theorem family_marked (c : Bool) : ∀ᶠ t in 𝓝 0, Marked c (family c t) :=
  (params_valid c).mono fun _ h => marked_assemble c h

private def recover (c : Bool) (H : Seed) : Point :=
  let x := tile c H 0 1 1 0
  ![x.im / (1+x.re), 2 * (coreA c H 0 0).im - 1, 2 * (coreA c H 0 1).im - 1]

private theorem tile_regular (c : Bool) (u v : Fin 3) :
    Regular (fun H => tile c H u v) base := by
  intro i j
  let r := rowOrder c (slot u i)
  let k := colOrder c (slot v j)
  let first := (ContinuousLinearMap.proj r : Seed →L[ℝ] (Fin 6 → ℂ))
  let second := (ContinuousLinearMap.proj k : (Fin 6 → ℂ) →L[ℝ] ℂ)
  exact (second.comp first).analyticAt _

private theorem recover_analytic (c : Bool) : AnalyticAt ℝ (recover c) base := by
  have x : AnalyticAt ℝ (fun H => tile c H 0 1 1 0) base := tile_regular c 0 1 1 0
  have ax : Regular (coreA c) base :=
    (((tile_regular c 1 0).adjoint.mul (tile_regular c 1 1)).mul
      (tile_regular c 0 1).adjoint).scale _
  have center : tile c base 0 1 1 0 = 1 := by
    rw [← at_origin c, tile_assemble]
    rfl
  have den : 1 + (tile c base 0 1 1 0).re ≠ 0 := by norm_num [center]
  have im (i : Fin 2) : AnalyticAt ℝ (fun H => 2 * (coreA c H 0 i).im - 1) base :=
    (analyticAt_const.mul ((Complex.imCLM.analyticAt _).comp (ax 0 i))).sub analyticAt_const
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact ((Complex.imCLM.analyticAt _).comp x).div
      (analyticAt_const.add ((Complex.reCLM.analyticAt _).comp x)) den
  · exact im 0
  · exact im 1

private theorem recover_local (c : Bool) :
    ∀ᶠ t in 𝓝 0, recover c (family c t) = t := by
  filter_upwards [params_valid c] with t h
  have x : tile c (family c t) 0 1 1 0 = spin (t 0) := by
    rw [family, tile_assemble]
    rfl
  have a : coreA c (family c t) = core (params c t).a (params c t).b :=
    coreA_assemble c (params c t) h.x h.y
  simp only [recover, x, a, spin_inverse]
  funext i
  fin_cases i
  · rfl
  · change 2 * ((1+t 1)/2) - 1 = t 1
    ring
  · change 2 * ((1+t 2)/2) - 1 = t 2
    ring

theorem family_inverse (c : Bool) :
    ∃ R : Seed → Point, AnalyticAt ℝ R base ∧ ∀ᶠ t in 𝓝 0, R (family c t) = t :=
  ⟨recover c, recover_analytic c, recover_local c⟩

theorem family_injective (c : Bool) : Function.Injective (fderiv ℝ (family c) 0) := by
  have back : DifferentiableAt ℝ (recover c) (family c 0) := by
    rw [family_zero]
    exact (recover_analytic c).differentiableAt
  have eq : recover c ∘ family c =ᶠ[𝓝 0] id := recover_local c
  have d := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ back (family_analytic c).differentiableAt, fderiv_id] at d
  have left : Function.LeftInverse (fderiv ℝ (recover c) (family c 0))
      (fderiv ℝ (family c) 0) := fun t => DFunLike.congr_fun d t
  exact left.injective

end BHKarlsson
end
