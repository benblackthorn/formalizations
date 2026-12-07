/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import HadamardCount.LatticePoints.Gaussian.GaussianConvergence
import HadamardCount.LatticePoints.Gaussian.PeriodSums
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import HadamardCount.LatticePoints.Gaussian.GaussianMaximum

/-!
# The Gaussian mass of a lattice of small covolume

Folding the Gaussian integral over a fundamental domain, with `G(x) ≤ G(0)`, gives
`(π/a)^{n/2} ≤ G(0) covol(L)` for the Gaussian mass `G(0) = ∑_z e^{-a‖z‖²}` of a lattice `L`
of full rank in dimension `n`. At precision `a = π/e` and covolume at most one, this gives
`log G(0) ≥ n/2`, so the isotropic point has penalized Gaussian mass at least one.
-/

public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Module
open scoped ENNReal InnerProductSpace Real
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- For a basis `b` of `E` and `a > 0`, `(π/a)^{n/2} ≤ G(0) covol(L)`, where
`G(0) = ∑_z e^{-a‖z‖²}` over the lattice `L` of `b`. -/
theorem basisGaussian_isotropic_mass (b : Basis (Fin n) ℝ E) (a : ℝ) (ha : 0 < a) :
    ENNReal.ofReal ((Real.pi/a)^((finrank ℝ E : ℝ)/2)) ≤
      ENNReal.ofReal (basisGaussianMass b.equivFunL.symm a 0) * volume (ZSpan.fundamentalDomain b)
        := by
  let K := basisLattice b
  let F := ZSpan.fundamentalDomain b
  let g := gaussianWeight (E:=E) a
  let : Countable K := Countable.of_equiv (Fin n → ℤ)
    (b.restrictScalars ℤ).equivFun.toEquiv.symm
  have hF : IsAddFundamentalDomain K F volume := ZSpan.isAddFundamentalDomain' b volume
  have hg : Measurable g := by unfold g gaussianWeight; fun_prop
  have hI := GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=E) ha
  have hInt : Integrable (fun z:E => Real.exp (-a*‖z‖^2)) volume := by
    by_contra hf
    rw [integral_undef hf] at hI
    exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos ha) _).ne hI
  calc
    _ = ∫⁻ y:E, g y := by
      rw [← hI, ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ =>
        (Real.exp_pos _).le)]
      rfl
    _ = ∑' k : K, ∫⁻ y in F, g ((k:E)+y) :=
      hF.lintegral_eq_tsum'' g
    _ = ∫⁻ y in F, ∑' k : K, g ((k:E)+y) := (lintegral_tsum
      (μ:=volume.restrict F) (f:=fun (k:K) (y:E) => g ((k:E)+y))
      (fun k => (hg.comp (measurable_const_add (k:E))).aemeasurable)).symm
    _ ≤ ∫⁻ _y in F, ENNReal.ofReal (basisGaussianMass b.equivFunL.symm a 0) := by
      apply lintegral_mono
      intro y
      change periodMass K g y ≤ _
      rw [periodMass_basis_gaussian b a ha]
      exact ENNReal.ofReal_le_ofReal (basisGaussianMass_le_center b.equivFunL.symm a ha y)
    _ = _ := setLIntegral_const _ _

/-- If the lattice of `b` has covolume at most one, then
`log ∑_z e^{-(π/e)‖z‖²} ≥ n/2`. -/
theorem basisGaussian_exp_isotropic (b : Basis (Fin n) ℝ E)
    (hcovol : volume (ZSpan.fundamentalDomain b) ≤ 1) :
    (finrank ℝ E : ℝ)/2 ≤ Real.log (basisGaussianMass b.equivFunL.symm (Real.pi/Real.exp 1) 0) := by
  let a := Real.pi/Real.exp 1
  have ha : 0 < a := div_pos Real.pi_pos (Real.exp_pos _)
  have h := (basisGaussian_isotropic_mass b a ha).trans
    ((mul_le_mul_of_nonneg_left hcovol bot_le).trans_eq (mul_one _))
  have hπ : Real.pi/a = Real.exp 1 := by dsimp [a]; field_simp [Real.pi_ne_zero]
  rw [hπ, ← Real.exp_mul, one_mul] at h
  have hreal : Real.exp ((finrank ℝ E : ℝ)/2) ≤ basisGaussianMass b.equivFunL.symm a 0 :=
    (ENNReal.ofReal_le_ofReal_iff (basisGaussianMass_pos b.equivFunL.symm a ha 0).le).mp h
  exact (Real.le_log_iff_exp_le (basisGaussianMass_pos b.equivFunL.symm a ha 0)).mpr hreal

end HadamardCount.LatticePoints
