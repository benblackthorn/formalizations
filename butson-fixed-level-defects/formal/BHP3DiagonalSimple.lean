module

public import BHP3ListedTen
public import BHP3ListedProfile
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

public section

/- This assertion keeps both inverse matrices, not just the factor
product. The raw dimensions on the two sides can have different labels. -/
namespace BHP3Rect.Spectrum.Listed
open Polynomial

/-- A diagonalization with specified diagonal and a two-sided inverse basis matrix. -/
@[expose] def Display {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (μ : J → ℂ) : Prop :=
  ∃ (E : Matrix I J ℂ) (D : Matrix J I ℂ),
    E*D = 1 ∧ D*E = 1 ∧ A*E = E * Matrix.diagonal μ

theorem simple {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (μ : I → ℂ) (hi : Function.Injective μ)
    (hp : A.charpoly = ∏ i, ((X : ℂ[X]) - C (μ i))) : Display A μ := by
  have ha (i : I) : Module.End.HasEigenvalue A.mulVecLin (μ i) := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    rw [Matrix.charpoly_mulVecLin, hp]
    change (∏ j, ((X : ℂ[X]) - C (μ j))).eval (μ i) = 0
    rw [eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨i,Finset.mem_univ _,by rw [eval_sub,eval_X,eval_C,sub_self]⟩
  let v := fun i => Classical.choose (ha i).exists_hasEigenvector
  have hv (i : I) : Module.End.HasEigenvector A.mulVecLin (μ i) (v i) :=
    Classical.choose_spec (ha i).exists_hasEigenvector
  have ind := Module.End.eigenvectors_linearIndependent' A.mulVecLin μ hi v hv
  let E : Matrix I I ℂ := Matrix.of fun i j => v j i
  have col : LinearIndependent ℂ E.col := ind
  have unit : IsUnit E := Matrix.linearIndependent_col_iff_isUnit.mp col
  have det : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp unit
  refine ⟨E,E⁻¹,Matrix.mul_nonsing_inv E det,Matrix.nonsing_inv_mul E det,?_⟩
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, mul_comm (E i j) (μ j)]
  have hj := (hv j).apply_eq_smul
  rw [Matrix.mulVecLin_apply] at hj
  exact congrFun hj i

end BHP3Rect.Spectrum.Listed
