module

public import BHP3StackTangent
public import BHP3PivotTransfer
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/- The actual stacked row matrix: index (coefficient, first row,
second row) and cell (source row, source column). -/
namespace BHP3Rect.Stack

variable {I K L J : Type} [Field K] [Field L] [Fintype I]

/-- Evaluate one row-difference equation using the specified exponent weights. -/
@[expose] noncomputable def checkRow (w : F → K) (A : I → I → F) (x : I × I → K) (i k : I) : K :=
  ∑ j : I, w (A i j - A k j) * (x (i,j) - x (k,j))

/-- Every weighted equation vanishes for every ordered row pair. -/
@[expose] def Satisfies (w : J → F → K) (A : I → I → F) (x : I × I → K) : Prop :=
  ∀ (a : J) (i k : I), checkRow (w a) A x i k = 0

variable [DecidableEq I]

/-- Coefficient of one phase coordinate in the stacked weighted row system. -/
noncomputable def system (w : J → F → K) (A : I → I → F)
    (r : J × I × I) (p : I × I) : K :=
  let c := w r.1 (A r.2.1 p.2 - A r.2.2 p.2)
  (if p.1 = r.2.1 then c else 0) - (if p.1 = r.2.2 then c else 0)

theorem read_dot (σ : K →+* L) (w : J → F → K) (A : I → I → F)
    (x : I × I → L) (a : J) (i k : I) :
    Pivot.dot σ (system w A (a,i,k)) x =
      checkRow (fun b => σ (w a b)) A x i k := by
  rw [Pivot.dot,Fintype.sum_prod_type_right,checkRow]
  apply Finset.sum_congr rfl
  intro j _
  unfold system
  simp only [map_sub, apply_ite σ, map_zero, sub_mul, mul_sub, ite_mul, zero_mul,
    Finset.sum_sub_distrib]
  simp

theorem read_system (σ : K →+* L) (w : J → F → K) (A : I → I → F)
    (x : I × I → L) :
    (∀ r, Pivot.dot σ (system w A r) x = 0) ↔
      Satisfies (fun a b => σ (w a b)) A x := by
  constructor
  · intro h a i k
    exact (read_dot σ w A x a i k).symm.trans (h (a,i,k))
  · rintro h ⟨a,i,k⟩
    exact (read_dot σ w A x a i k).trans (h a i k)

theorem descend [Fintype J] (σ : K →+* ℂ) (χ : Phase ℂ) (A : I → I → F)
    (w : J → F → K) (U : Submodule ℂ (I × I → ℂ))
    (hk : ∀ x : I × I → K, Rows.Valid χ A 1 (fun p => σ (x p)) ↔ Satisfies w A x)
    (hc : ∀ y, y ∈ U ↔ Satisfies (fun a b => σ (w a b)) A y) :
    Module.finrank K (tangent σ χ A) = Module.finrank ℂ U := by
  apply Pivot.transfer σ (system w A) (flatten I K) (LinearEquiv.refl ℂ (I × I → ℂ))
    (tangent σ χ A) U
  · intro X
    rw [tangent_iff,hk,read_system]; rfl
  · intro y
    rw [hc,read_system]; rfl

end BHP3Rect.Stack
