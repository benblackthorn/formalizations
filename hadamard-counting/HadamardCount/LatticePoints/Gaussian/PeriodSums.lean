/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.LatticePoints
public import HadamardCount.LatticePoints.Gaussian.GaussianConvergence
public import HadamardCount.LatticePoints.Gaussian.Periodization

/-!
# The periodization of a Gaussian over a lattice

For a basis `b` of `E` and `a > 0`, the periodization of `e^{-a‖x‖²}` over the lattice
`basisLattice b` is the Gaussian mass `basisGaussianMass` of the translate, written in
integer coordinates.
-/

public section

noncomputable section
open Module MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace

namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

private def indexEquiv (b : Basis (Fin n) ℝ E) : (Fin n → ℤ) ≃ basisLattice b :=
  (b.restrictScalars ℤ).equivFun.toEquiv.symm

omit [MeasurableSpace E] [BorelSpace E] in
private lemma indexEquiv_coe (b : Basis (Fin n) ℝ E) (z : Fin n → ℤ) :
    ((indexEquiv b z : basisLattice b) : E) = basisIntegerMap b.equivFunL.symm z := by
  change (((b.restrictScalars ℤ).equivFun.symm z : Submodule.span ℤ (Set.range b)) : E) =
    b.equivFun.symm (fun i => (z i : ℝ))
  rw [Basis.equivFun_symm_apply, Basis.equivFun_symm_apply, Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower, Basis.restrictScalars_apply, Int.cast_smul_eq_zsmul]

omit [MeasurableSpace E] [BorelSpace E] in
theorem periodMass_basis_gaussian (b : Basis (Fin n) ℝ E) (a : ℝ) (ha : 0 < a) (y : E) :
    periodMass (basisLattice b) (gaussianWeight a) y =
      ENNReal.ofReal (basisGaussianMass b.equivFunL.symm a y) := by
  unfold periodMass basisGaussianMass
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
       (summable_basis_gaussian b.equivFunL.symm a ha y)]
  rw [← (indexEquiv b).tsum_eq (fun z : basisLattice b => gaussianWeight a ((z:E)+y))]
  simp only [indexEquiv_coe, gaussianWeight]

end HadamardCount.LatticePoints
