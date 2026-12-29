module

public import BHP3RowsBalance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

public section

/- Ordered row equations. The sign is row i minus row k. The
extra i=k row is only introduced after proving it identically zero. -/
namespace BHP3Rect.Rows
open Square

variable {I : Type*} {χ : Phase ℂ} {A : I → I → F} {u : F}

/-- Phase quotient of two rows at column `j` after the exponent twist. -/
@[expose] noncomputable def weight (χ : Phase ℂ) (A : I → I → F) (u : F) (i k j : I) : ℂ :=
  χ.val (u * (A i j - A k j))

variable [Fintype I]

/-- Weighted row difference in the linearized orthogonality equations. -/
@[expose] noncomputable def residual (χ : Phase ℂ) (A : I → I → F) (u : F)
    (x : I × I → ℂ) (i k : I) : ℂ :=
  ∑ j : I, weight χ A u i k j * (x (i,j) - x (k,j))

/-- Every distinct row pair has zero linearized residual. -/
@[expose] def Valid (χ : Phase ℂ) (A : I → I → F) (u : F) (x : I × I → ℂ) : Prop :=
  ∀ i k : I, i ≠ k → residual χ A u x i k = 0

theorem all_rows {x : I × I → ℂ} (hx : Valid χ A u x) (i k : I) :
    residual χ A u x i k = 0 := by
  by_cases h : i = k
  · subst k
    simp [residual]
  · exact hx i k h

theorem swap_index (χ : Phase ℂ) (A : I → I → F) (u : F) (i k s t j : I) :
    weight χ A u i k j * operator χ A u (i,j) (s,t) =
      weight χ A u i k t * operator χ A u (s,t) (k,j) := by
  have e : u * (A i j - A k j) + u * rectangle A (i,j) (s,t) =
      u * (A i t - A k t) + u * rectangle A (s,t) (k,j) := by
    simp only [rectangle]
    ring1
  simp only [weight,operator,Matrix.of_apply]
  rw [mul_left_comm,← χ.add, e,χ.add,mul_left_comm]

theorem row_factor (χ : Phase ℂ) (A : I → I → F) (u : F) (i s j t : I) :
    operator χ A u (i,j) (s,t) =
      ((Fintype.card I : ℂ)⁻¹ * weight χ A u s i j) * weight χ A u i s t := by
  have e : u * rectangle A (i,j) (s,t) = u * (A s j - A i j) + u * (A i t - A s t) := by
    simp only [rectangle]
    ring1
  simp only [operator,Matrix.of_apply,e,χ.add,weight,mul_assoc]

end BHP3Rect.Rows
