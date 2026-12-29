module

public import BHP3RowsEntries
public import BHP3OrderedCells

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Over K use actual K entries and the indicated scalar inclusion.
There is no restriction of scalars of the whole complex kernel. -/
namespace BHP3Rect.Stack
open Rows

variable {I K : Type} [Field K]

variable [Fintype I] (σ : K →+* ℂ) (χ : Phase ℂ) (A : I → I → F)

/-- Phase tangent obtained by embedding the velocity entries into the complex row equations. -/
def tangent : Submodule K (Matrix I I K) where
  carrier := {X | Valid χ A 1 (fun p => σ (X p.1 p.2))}
  zero_mem' := by
    change Valid χ A 1 (fun p => σ ((0 : Matrix I I K) p.1 p.2))
    intro i k _
    simp [Rows.residual]
  add_mem' := by
    intro X Y h g
    change Valid χ A 1 (fun p => σ (X p.1 p.2)) at h
    change Valid χ A 1 (fun p => σ (Y p.1 p.2)) at g
    change Valid χ A 1 (fun p => σ ((X+Y) p.1 p.2))
    intro i k hik
    refine Eq.trans ?_ (show Rows.residual χ A 1 (fun p => σ (X p.1 p.2)) i k +
        Rows.residual χ A 1 (fun p => σ (Y p.1 p.2)) i k = 0 by rw [h i k hik,g i k hik,add_zero])
    rw [Rows.residual,Rows.residual,Rows.residual,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.add_apply,map_add]
    ring1
  smul_mem' := by
    intro c X h
    change Valid χ A 1 (fun p => σ (X p.1 p.2)) at h
    change Valid χ A 1 (fun p => σ ((c • X) p.1 p.2))
    intro i k hik
    refine Eq.trans ?_ (show σ c * Rows.residual χ A 1 (fun p => σ (X p.1 p.2)) i k = 0 by
      rw [h i k hik,mul_zero])
    rw [Rows.residual,Rows.residual,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.smul_apply,smul_eq_mul,map_mul]
    ring1

theorem tangent_iff (X : Matrix I I K) :
    X ∈ tangent σ χ A ↔ Valid χ A 1 (fun p => σ (flatten I K X p)) := Iff.rfl

end BHP3Rect.Stack
