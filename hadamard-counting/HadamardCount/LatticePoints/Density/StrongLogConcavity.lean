/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Gaussian.GaussianRadial
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Submission.Commons.Analysis.Convex.contDiff_logLaplace_penalty

/-!
# Strong log-concavity and the Gaussian moment ratio

`StrongLogConcavity α f` says that `-log f - (α/2)‖x‖²` is convex. For `a > 0`, the moment
ratio `m = basisMomentRatio T a` satisfies
`2(log m(x) + log m(y)) ≤ log m(x + y) + log m(x - y)`. Its expression in terms of the
Laplace transform of the lattice Gaussian gives smoothness. A continuous function with
`2f(x) ≤ f(x + y) + f(x - y)` for all `x` and `y` is convex.
-/

public section

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology
namespace HadamardCount.LatticePoints.Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- `-log f - (α/2)‖x‖²` is convex. For smooth positive `f` this gives
`∇²(-log f) ⪰ αI` (`StrongLogConcavity.hessian`). -/
@[expose]
def StrongLogConcavity (α : ℝ) (f : E → ℝ) : Prop :=
  ConvexOn ℝ univ (fun x => -Real.log (f x) - α / 2 * ‖x‖^2)

/-- For `a > 0`, the moment ratio `m = basisMomentRatio T a` satisfies
`2(log m(x) + log m(y)) ≤ log m(x + y) + log m(x - y)` by the translate comparison
`gaussian_translate_comparison_basis_sq`. -/
theorem basisMomentRatio_log_second_diff (T : (Fin n → ℝ) ≃L[ℝ] E)
    (a : ℝ) (ha : 0<a) (x y : E) :
    2*(Real.log (basisMomentRatio T a x)+Real.log (basisMomentRatio T a y)) ≤
      Real.log (basisMomentRatio T a (x+y))+Real.log (basisMomentRatio T a (x-y)) := by
  let θ := basisGaussianMass T a
  have hp z : 0 < θ z := basisGaussianMass_pos T a ha z
  have h := gaussian_translate_comparison_basis_sq T a ha x y
  simp only [←basisGaussianMass_eq_toReal T a ha] at h
  change (θ x*θ y)^2 ≤ (θ 0)^2*(θ (x+y)*θ (x-y)) at h
  have hh := Real.log_le_log (pow_pos (mul_pos (hp x) (hp y)) 2) h
  rw [Real.log_pow, Real.log_mul (hp x).ne' (hp y).ne',
    Real.log_mul (pow_ne_zero 2 (hp 0).ne') (mul_ne_zero (hp (x+y)).ne' (hp (x-y)).ne'),
    Real.log_pow, Real.log_mul (hp (x+y)).ne' (hp (x-y)).ne'] at hh
  have ht z : Real.log (basisMomentRatio T a z) =
      a*‖z‖^2 + Real.log (θ z) - Real.log (θ 0) := by
    change Real.log (Real.exp (a*‖z‖^2)*θ z/θ 0) = _
    rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero _) (hp z).ne') (hp 0).ne',
      Real.log_mul (Real.exp_ne_zero _) (hp z).ne', Real.log_exp]
  simp only [ht]
  have hpar := parallelogram_law_with_norm ℝ x y
  push_cast at hh
  nlinarith [congrArg (fun t : ℝ => a*t) hpar]

/-- For `a > 0`, the moment ratio `basisMomentRatio T a` is smooth. -/
theorem basisMomentRatio_smooth [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : (Fin n → ℝ) ≃L[ℝ] E) (a : ℝ) (ha : 0<a) :
    ContDiff ℝ ⊤ (basisMomentRatio T a) := by
  let X := basisIntegerMap T
  let g := fun z : E => Real.exp (-a*‖z‖^2)
  let μ : Measure E := Measure.sum (fun z : Fin n → ℤ =>
    (1:ℝ≥0∞) • Measure.dirac (X z))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hK (K : ℝ) : Integrable (fun z => g z * Real.exp (K*‖z‖)) μ := by
    apply integrable_sum_dirac (fun _ => ENNReal.one_ne_top)
    have hs := (summable_basis_gaussian T (a/2) (by positivity) 0).mul_left
      (Real.exp (K^2/(2*a)))
    simp only [add_zero] at hs
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hs
    intro z
    simp only [ENNReal.toReal_one,one_mul,Real.norm_eq_abs,g,Real.abs_exp,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := sq_nonneg (a*‖X z‖-K)
    have ha' : 0 < 2*a := by positivity
    apply le_of_mul_le_mul_left _ ha'
    nlinarith [div_mul_cancel₀ (K^2) ha'.ne']
  let L := fun v : E => ∫ z, g z * Real.exp ⟪v,z⟫_ℝ ∂μ
  have hLs : ContDiff ℝ ⊤ L := by
    apply AnalyticOnNhd.contDiff
    intro v _
    exact Commons.Analysis.Convex.analyticAt_integral_exp_inner μ g
      (fun _ => (Real.exp_pos _).le) hg.aestronglyMeasurable (hK (‖v‖+1)) (by linarith)
  have hform : basisMomentRatio T a =
      fun x => L ((-2*a) • x) / basisGaussianMass T a 0 := by
    funext x
    unfold L μ
    rw [integral_sum_dirac (fun _ => ENNReal.one_ne_top)]
    have hre (z : Fin n → ℤ) :
        (1:ℝ≥0∞).toReal • (g (X z)*Real.exp ⟪(-2*a) • x, X z⟫_ℝ) =
          Real.exp (a*‖x‖^2)*Real.exp (-a*‖X z+x‖^2) := by
      simp only [ENNReal.toReal_one,one_smul,g,real_inner_smul_left,
        real_inner_comm x, ← Real.exp_add, norm_add_sq_real]
      congr 1
      ring
    rw [tsum_congr hre, tsum_mul_left]
    rfl
  rw [hform]
  exact (hLs.comp (by fun_prop)).div_const _

/-- A continuous `f` with `2f(x) ≤ f(x + y) + f(x - y)` for all `x` and `y` is convex. The
proof is a maximum principle: on a segment, `f` minus its chord has no positive
maximum. -/
theorem convexOn_univ_of_centered_midpoint (f : E → ℝ) (hf : Continuous f)
    (hm : ∀x y, 2*f x ≤ f (x+y)+f (x-y)) :
    ConvexOn ℝ univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let p := fun t : ℝ => (1-t) • x + t • y
  let g := fun t : ℝ => f (p t) - ((1-t)*f x + t*f y)
  have hg : Continuous g := by
    have hp : Continuous p := by dsimp [p]; fun_prop
    dsimp only [g]
    fun_prop
  have hg0 : g 0=0 := by simp [g,p]
  have hg1 : g 1=0 := by simp [g,p]
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hg.continuousOn
  have hle : g u ≤ 0 := by
    by_cases hm' : u ≤ 1/2
    · have ht : 2*u ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.1],by linarith⟩
      have he0 : p u - u • (y-x) = p 0 := by dsimp only [p]; module
      have he2 : p u + u • (y-x) = p (2*u) := by dsimp only [p]; module
      have hmid := hm (p u) (u • (y-x))
      rw [he0,he2] at hmid
      have hdiff : 2*g u ≤ g 0+g (2*u) := by dsimp only [g]; nlinarith
      rw [hg0,zero_add] at hdiff
      have hh : g (2*u) ≤ g u := hmax ht
      linarith
    · have ht : 2*u-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [hu.2]⟩
      have he2 : p u - (1-u) • (y-x) = p (2*u-1) := by dsimp only [p]; module
      have he1 : p u + (1-u) • (y-x) = p 1 := by dsimp only [p]; module
      have hmid := hm (p u) ((1-u) • (y-x))
      rw [he1,he2] at hmid
      have hdiff : 2*g u ≤ g 1+g (2*u-1) := by dsimp only [g]; nlinarith
      rw [hg1,zero_add] at hdiff
      have hh : g (2*u-1) ≤ g u := hmax ht
      linarith
  have hb' : g b ≤ 0 := (hmax ⟨hb,by linarith⟩).trans hle
  have hab' : 1-b=a := by linarith
  simpa only [g,p,hab',smul_eq_mul] using sub_nonpos.mp hb'

end HadamardCount.LatticePoints.Density
