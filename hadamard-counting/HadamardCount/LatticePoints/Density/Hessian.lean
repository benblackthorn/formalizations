/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Density.Existence
import Submission.Commons.Analysis.Calculus.FDeriv.iteratedFDeriv_two_apply_add
import Submission.Commons.Analysis.Convex.fderiv2_nonneg_of_convexOn
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The existence direction of Theorem 1.1 of Letwin, Reis and Rothvoss

For a smooth positive `f` with `-log f - (α/2)‖x‖²` convex, the second derivative of
`-log f` in every direction `v` is at least `α‖v‖²`. Applied to `LogConcaveDensity`, this
gives `exists_logConcave_density`, in the form the proof of Proposition 2.3 cites: if the
dual of a lattice of full rank is weakly stable, the lattice has a positive smooth
symmetric probability density `f` with `∇²(-log f) ⪰ (2π/e)I` whose periodization over the
lattice is the reciprocal of its covolume.
-/

public section

noncomputable section
open Module MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace HadamardCount.LatticePoints.Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- If `f` is smooth and positive and `-log f - (α/2)‖x‖²` is convex, the second
derivative of `-log f` at `x` in direction `v` is at least `α‖v‖²`. -/
theorem StrongLogConcavity.hessian {α : ℝ} {f : E → ℝ}
    (h : StrongLogConcavity α f) (hf : ContDiff ℝ ⊤ f) (hp : ∀ x, 0 < f x) (x v : E) :
    α*‖v‖^2 ≤ iteratedFDeriv ℝ 2 (fun z => -Real.log (f z)) x ![v,v] := by
  let p := fun z => -Real.log (f z)
  let q := fun z : E => α/2*‖z‖^2
  have hp' : ContDiff ℝ 2 p := ((hf.of_le (by simp)).log fun z => (hp z).ne').neg
  have hq' : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have h0 := Commons.Analysis.Convex.fderiv2_nonneg_of_convexOn (p-q) (hp'.sub hq') h x v
  have hh : 0 ≤ iteratedFDeriv ℝ 2 (p-q) x ![v,v] := by
    simpa [iteratedFDeriv_two_apply] using h0
  rw [iteratedFDeriv_sub_apply hp'.contDiffAt hq'.contDiffAt] at hh
  change 0 ≤ iteratedFDeriv ℝ 2 p x ![v,v] - iteratedFDeriv ℝ 2 q x ![v,v] at hh
  rw [show q=(fun z : E => (α/2)*‖z‖^2) from rfl,
    Commons.Analysis.Asymptotics.iteratedFDeriv_two_mul_norm_sq] at hh
  dsimp only [p] at hh
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The density of a `LogConcaveDensity` has second derivative of `-log f` at least
`(2π/e)‖v‖²` in every direction `v`. -/
theorem LogConcaveDensity.hessian {b : Basis (Fin n) ℝ E} (P : LogConcaveDensity b) (x v : E) :
    (2*Real.pi/Real.exp 1)*‖v‖^2 ≤
      iteratedFDeriv ℝ 2 (fun z => -Real.log (P.density z)) x ![v,v] :=
  P.curvature.hessian P.smooth P.positive x v

/-- The existence direction of Theorem 1.1 of Letwin, Reis and Rothvoss. If the dual of
the lattice `L` spanned by the basis `b` is weakly stable, there is a positive smooth `f`
such that `densityMeasure f` is a probability measure invariant under `x ↦ -x`, the second
derivative of `-log f` is at least `(2π/e)‖v‖²` in every direction `v`, that is
`∇²(-log f) ⪰ (2π/e)I`, and `∑_{z ∈ L} f(z + x) = 1/covol(L)` for every `x`. -/
theorem exists_logConcave_density : ExistsLogConcaveDensity := by
  intro E _ _ n _ _ _ b h
  obtain ⟨P⟩ := logConcaveDensity_of_dualWeaklyStable b h
  exact ⟨P.density, P.positive, P.smooth.of_le le_top, P.probability,
    P.symmetric, P.hessian, P.periodization⟩

end HadamardCount.LatticePoints.Density
