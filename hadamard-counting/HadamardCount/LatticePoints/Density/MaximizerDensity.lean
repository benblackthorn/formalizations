/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Density.StrongLogConcavity
public import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerSpan
public import HadamardCount.LatticePoints.Gaussian.GaussianDensity
import HadamardCount.LatticePoints.Gaussian.Quartic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The Gaussian density at a maximizer of the penalized Gaussian mass

`densityParameter` is the parameter `s = (4πe)^{-1/2}` of the trace penalty, at which
`2πe s² = 1/2`. `PeriodicDensity α L` collects a positive, smooth, even function `f` with
`-log f - (α/2)‖x‖²` convex whose periodization `∑_{z ∈ L} f(z + x)` is one. Let `B`
maximize the trace-penalized Gaussian mass of a lattice at `s = densityParameter`, and let
`v` be a basis of the lattice points in the span of `B`. In the coordinates of
`familyWhitener B`, the Gaussian density of the lattice spanned by `v` is such a function
with `α = densityCurvature = 2π/e` (`maximizerDensity`). The covariance bound at
the maximizer gives the curvature, through the quadratic lower bound on the moment ratio
and its dyadic limit.
-/

public section

noncomputable section
open Module MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace
namespace HadamardCount.LatticePoints.Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d k : ℕ}

/-- The parameter `s = (4πe)^{-1/2}` of the trace penalty, at which the curvature is
`2π/e` (`densityCurvature_eq_penalty`). -/
@[expose]
def densityParameter : ℝ := Real.sqrt (1 / (4 * Real.pi * Real.exp 1))

theorem densityParameter_pos : 0 < densityParameter := by
  unfold densityParameter
  positivity

theorem densityParameter_sq : densityParameter ^ 2 = 1 / (4 * Real.pi * Real.exp 1) :=
  Real.sq_sqrt (by positivity)

theorem densityParameter_exp : 2 * Real.pi * densityParameter ^ 2 * Real.exp 1 = 1 / 2 := by
  rw [densityParameter_sq]
  field_simp [Real.pi_ne_zero, Real.exp_ne_zero]
  norm_num

/-- A positive, smooth, even function `f` with `-log f - (α/2)‖x‖²` convex and
periodization `∑_{z ∈ L} f(z + x)` equal to one. For a lattice of full rank, `f`
divided by the covolume is a probability density
(`LogConcaveDensity.ofPeriodicDensity`). -/
structure PeriodicDensity (α : ℝ) (L : Submodule ℤ E) where
  /-- The underlying positive periodic-sum function on `E`. -/
  f : E → ℝ
  positive : ∀ x, 0 < f x
  smooth : ContDiff ℝ ⊤ f
  even : ∀ x, f (-x) = f x
  curvature : StrongLogConcavity α f
  period : ∀ x, (∑' z : L, ENNReal.ofReal (f ((z:E)+x))) = 1

/-- The curvature `2π/e` of Theorem 1.1 of Letwin, Reis and Rothvoss. -/
@[expose]
def densityCurvature : ℝ := 2*Real.pi/Real.exp 1

theorem densityCurvature_pos : 0 < densityCurvature := by unfold densityCurvature; positivity

theorem densityCurvature_eq_penalty : densityCurvature = 8*Real.pi^2*densityParameter^2 := by
  rw [densityParameter_sq]
  unfold densityCurvature
  field_simp [Real.pi_ne_zero, Real.exp_ne_zero]
  ring

variable [FiniteDimensional ℝ E]

/-- Integer coordinates on the span of a real basis over `ℤ`. -/
@[expose]
def integerBasisEquiv (b : Basis (Fin n) ℝ E) :
    (Fin n → ℤ) ≃ Submodule.span ℤ (Set.range b) :=
  (b.restrictScalars ℤ).equivFun.toEquiv.symm

omit [FiniteDimensional ℝ E] in
theorem integerBasisEquiv_val (b : Basis (Fin n) ℝ E) (z : Fin n → ℤ) :
    ((integerBasisEquiv b z : Submodule.span ℤ (Set.range b)) : E) =
      basisIntegerMap b.equivFunL.symm z := by
  change (((b.restrictScalars ℤ).equivFun.symm z : Submodule.span ℤ (Set.range b)) : E) =
    b.equivFun.symm (fun i => (z i : ℝ))
  rw [Basis.equivFun_symm_apply, Basis.equivFun_symm_apply, Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower, Basis.restrictScalars_apply, Int.cast_smul_eq_zsmul]

theorem gaussianMass_neg {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (T : (Fin n → ℝ) ≃L[ℝ] D) (a : ℝ) (x : D) :
    basisGaussianMass T a (-x) = basisGaussianMass T a x := by
  unfold basisGaussianMass
  rw [← (Equiv.neg (Fin n → ℤ)).tsum_eq
    (fun z => Real.exp (-a*‖basisIntegerMap T z + -x‖^2))]
  simp only [Equiv.neg_apply, map_neg, ← neg_add, norm_neg]

/-- Let `B` maximize the trace-penalized Gaussian mass at `s = densityParameter`, and let
`v` be a basis of the lattice points in the span of `B`. The Gaussian density
`periodicGaussianDensity` of the lattice spanned by `v`, read through `familyWhitener B`, is a
`PeriodicDensity` for that lattice with curvature `2π/e`. -/
@[expose]
def maximizerDensity (b : Basis (Fin n) ℝ E) (B : Fin d → E)
    (hbest : ∀ C : Fin d → E,
      penalizedGaussianMass b.equivFunL.symm densityParameter C ≤
        penalizedGaussianMass b.equivFunL.symm densityParameter B)
    (v : Basis (Fin k) ℝ (familySpan B))
    (hblock : Set.range (fun z => ((basisIntegerMap v.equivFunL.symm z : familySpan B) : E)) =
      Set.range (basisIntegerMap b.equivFunL.symm) ∩ (familySpan B : Set E)) :
    PeriodicDensity densityCurvature (Submodule.span ℤ (Set.range v)) where
  f x := periodicGaussianDensity (whitenedSubspaceBasis B v) Real.pi (familyWhitener B x)
  positive x := periodicGaussianDensity_pos (whitenedSubspaceBasis B v) _ Real.pi_pos _
  smooth := by
    let W := familyWhitener B
    let T := whitenedSubspaceBasis B v
    let D := LinearMap.range (familyCoeffs B)
    let : MeasurableSpace D := borel _
    have : BorelSpace D := ⟨rfl⟩
    let m := fun x : familySpan B => basisMomentRatio T Real.pi (W x)
    let p := fun x : familySpan B => periodicGaussianDensity T Real.pi (W x)
    have hm (x) : 0 < m x := basisMomentRatio_pos T _ Real.pi_pos _
    have hpm (x) : p x * m x = (basisGaussianMass T Real.pi 0)⁻¹ :=
      periodicGaussianDensity_mul_ratio T _ Real.pi_pos _
    have hmf : ContDiff ℝ ⊤ m := (basisMomentRatio_smooth T _ Real.pi_pos).comp W.contDiff
    have heq : p = fun x => (basisGaussianMass T Real.pi 0)⁻¹ / m x := by
      funext x
      exact (eq_div_iff (hm x).ne').mpr (hpm x)
    change ContDiff ℝ ⊤ p
    rw [heq]
    exact contDiff_const.div hmf (fun x => (hm x).ne')
  even x := by
    simp only [periodicGaussianDensity, map_neg, norm_neg, gaussianMass_neg]
  curvature := by
    let W := familyWhitener B
    let T := whitenedSubspaceBasis B v
    let D := LinearMap.range (familyCoeffs B)
    let : MeasurableSpace D := borel _
    have : BorelSpace D := ⟨rfl⟩
    let m := fun x : familySpan B => basisMomentRatio T Real.pi (W x)
    let p := fun x : familySpan B => periodicGaussianDensity T Real.pi (W x)
    let K := 4 * Real.pi ^ 2 * densityParameter ^ 2
    have H : 0 < basisGaussianMass T Real.pi 0 := basisGaussianMass_pos T _ Real.pi_pos _
    have hm (x) : 0 < m x := basisMomentRatio_pos T _ Real.pi_pos _
    have hp (x) : 0 < p x := periodicGaussianDensity_pos T _ Real.pi_pos _
    have hpm (x) : p x * m x = (basisGaussianMass T Real.pi 0)⁻¹ :=
      periodicGaussianDensity_mul_ratio T _ Real.pi_pos _
    have hs : ContDiff ℝ ⊤ p := by
      have hmf : ContDiff ℝ ⊤ m := (basisMomentRatio_smooth T _ Real.pi_pos).comp W.contDiff
      have heq : p = fun x => (basisGaussianMass T Real.pi 0)⁻¹ / m x := by
        funext x
        exact (eq_div_iff (hm x).ne').mpr (hpm x)
      rw [heq]
      exact contDiff_const.div hmf (fun x => (hm x).ne')
    have hl (x : familySpan B) : 1 + K * ‖x‖ ^ 2 ≤ m x := by
      have hcov := maximizer_span_second_ge b densityParameter_pos B hbest v hblock x
      let S := ∑' z,
        Real.exp (-Real.pi * ‖basisIntegerMap T z‖ ^ 2) * ⟪basisIntegerMap T z, W x⟫_ℝ ^ 2
      have hcov' : 2 * densityParameter ^ 2 * ‖x‖ ^ 2 ≤ S / basisGaussianMass T Real.pi 0 :=
        (le_div_iff₀ H).mpr hcov
      calc
        _ = 1 + (2 * Real.pi ^ 2) * (2 * densityParameter ^ 2 * ‖x‖ ^ 2) := by
          dsimp only [K]; ring
        _ ≤ 1 + (2 * Real.pi ^ 2) * (S / basisGaussianMass T Real.pi 0) := by gcongr
        _ = 1 + (2 * Real.pi ^ 2) * S / basisGaussianMass T Real.pi 0 := by ring
        _ ≤ _ := basisMomentRatio_second_lower T _ Real.pi_pos _
    have hd (x : familySpan B) : m x ^ 4 ≤ m ((2 : ℝ) • x) := by
      simpa only [m, map_smul] using basisMomentRatio_quartic T _ Real.pi_pos (W x)
    have hlow (x : familySpan B) : K * ‖x‖ ^ 2 ≤ Real.log (m x) :=
      log_lower_of_quartic_doubling m K (by dsimp [K]; positivity) hl hd x
    unfold StrongLogConcavity
    change ConvexOn ℝ univ (fun x => -Real.log (p x) - densityCurvature / 2 * ‖x‖ ^ 2)
    have hpK : densityCurvature / 2 = K := by rw [densityCurvature_eq_penalty]; dsimp [K]; ring
    rw [hpK]
    apply convexOn_univ_of_centered_midpoint _
      (((hs.continuous.log fun x => (hp x).ne').neg).sub (continuous_const.mul
        (continuous_norm.pow 2)))
    intro x y
    have hlog (z) : -Real.log (p z) =
        Real.log (m z) + Real.log (basisGaussianMass T Real.pi 0) := by
      have hl' := congrArg Real.log (hpm z)
      rw [Real.log_mul (hp z).ne' (hm z).ne', Real.log_inv] at hl'
      linarith
    have hmid := basisMomentRatio_log_second_diff T _ Real.pi_pos (W x) (W y)
    rw [← map_add, ← map_sub] at hmid
    change 2 * (Real.log (m x) + Real.log (m y)) ≤
      Real.log (m (x + y)) + Real.log (m (x - y)) at hmid
    change 2 * (-Real.log (p x) - K * ‖x‖ ^ 2) ≤
      (-Real.log (p (x + y)) - K * ‖x + y‖ ^ 2) + (-Real.log (p (x - y)) - K * ‖x - y‖ ^ 2)
    rw [hlog x, hlog (x + y), hlog (x - y)]
    nlinarith [hlow y, congrArg (fun t : ℝ => K * t) (parallelogram_law_with_norm ℝ x y)]
  period x := by
    let W := familyWhitener B
    let T := whitenedSubspaceBasis B v
    let p := fun y : familySpan B => periodicGaussianDensity T Real.pi (W y)
    change (∑' z : Submodule.span ℤ (Set.range v), ENNReal.ofReal (p ((z : familySpan B) + x))) = 1
    rw [← (integerBasisEquiv v).tsum_eq]
    change (∑' z, ENNReal.ofReal (p (((integerBasisEquiv v z : Submodule.span ℤ (Set.range v)) :
      familySpan B) + x))) = 1
    simp only [integerBasisEquiv_val, p, map_add]
    exact periodicGaussianDensity_period T _ Real.pi_pos (W x)

end HadamardCount.LatticePoints.Density
