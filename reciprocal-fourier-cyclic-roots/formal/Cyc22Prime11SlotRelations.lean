module

public import Cyc22PrimeInterpolation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.C22PrimeSlotRead

noncomputable section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

local notation "F₁₁" => ZMod 11

theorem slot_bound {d : ℕ} (g : Fin (d+1) → F₁₁) :
    (∑ i : Fin (d+1), monomial i.val (g i)).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have ne : i.val ≠ k := ne_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hk)
  simp [coeff_monomial,ne.symm]

theorem slot_zero {n : ℕ} (g : Fin n → F₁₁)
    (h : (∑ i : Fin n, monomial i.val (g i)) = 0) (i : Fin n) : g i = 0 := by
  have e : (∑ j : Fin n, monomial j.val (g j)).coeff i.val = 0 := by rw [h,coeff_zero]
  rw [finsetSum_coeff,Finset.sum_eq_single i] at e
  · simpa [coeff_monomial] using e
  · intro j _ hj
    have ne : j.val ≠ i.val := fun eq => hj (Fin.ext eq)
    simp [coeff_monomial,ne.symm]
  · simp

theorem slot_eval {n : ℕ} (g : Fin n → F₁₁) (z : F₁₁) :
    (∑ i : Fin n, monomial i.val (g i)).eval z = ∑ i, g i * z^i.val := by
  change (evalRingHom z) (∑ i : Fin n, monomial i.val (g i)) = _
  rw [map_sum]
  simp only [coe_evalRingHom,eval_monomial]

theorem singular_relation (A : Matrix (Fin 8) (Fin 8) F₁₁) (hz : A.det = 0) :
    ∃ g : Fin 8 → F₁₁, g ≠ 0 ∧ ∀ j, ∑ i, g i * A i j = 0 := by
  classical
  by_contra none
  have hi : Function.Injective A.vecMul := by
    intro u v huv
    change A.vecMul u = A.vecMul v at huv
    by_contra ne
    have zero : A.vecMul (u-v) = 0 := by rw [Matrix.sub_vecMul,huv,sub_self]
    exact none ⟨u-v,sub_ne_zero.mpr ne,fun j => congrFun zero j⟩
  have unit : IsUnit A := Matrix.vecMul_injective_iff_isUnit.mp hi
  exact ((Matrix.isUnit_iff_isUnit_det A).mp unit).ne_zero hz

end

end Legendre.Kary.Signed.C22PrimeSlotRead
