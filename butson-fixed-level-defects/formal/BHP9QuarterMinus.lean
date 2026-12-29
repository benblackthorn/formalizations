module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel

public section

noncomputable section
namespace BHP9.Packing.Quarter

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The square of the matrix has a nonzero eigenvector with eigenvalue minus one. -/
@[expose] def Minus (U : Matrix J J ℂ) : Prop :=
  ∃ v : J → ℂ, v ≠ 0 ∧ (U^2).mulVec v = -v

theorem minus_iff (U : Matrix J J ℂ) : (U^2+1).det = 0 ↔ Minus U := by
  have inj : Function.Injective (U^2+1).mulVec ↔ (U^2+1).det ≠ 0 := by
    rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  constructor
  · intro det
    by_contra no
    have yes : Function.Injective (U^2+1).mulVec := by
      intro x y e
      by_contra h
      apply no
      refine ⟨x-y,sub_ne_zero.mpr h,?_⟩
      have t : (U^2+1).mulVec (x-y) = 0 := by rw [Matrix.mulVec_sub,e,sub_self]
      rw [Matrix.add_mulVec,Matrix.one_mulVec] at t
      calc
        _ = (U^2).mulVec (x-y) + (x-y) - (x-y) := by abel
        _ = _ := by rw [t,zero_sub]
    exact inj.mp yes det
  · rintro ⟨v,nv,h⟩
    by_contra ne
    apply nv
    apply inj.mpr ne
    rw [Matrix.mulVec_zero,Matrix.add_mulVec,Matrix.one_mulVec,h,neg_add_cancel]

end BHP9.Packing.Quarter
end
