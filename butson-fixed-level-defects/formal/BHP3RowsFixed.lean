module

public import BHP3RowsRecover

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Reverse implication: transform a residual and use the horizontal
probe. Validity here is still a condition on ordered complex rows. -/
namespace BHP3Rect.Rows
open Square

variable {I : Type*} [Fintype I] [DecidableEq I]
  {χ : Phase ℂ} {A : I → I → F} {u : F}

omit [DecidableEq I] in
theorem row_consequence {x : I × I → ℂ} (hx : Valid χ A u x) (i j s : I) :
    (∑ t : I, operator χ A u (i,j) (s,t) * x (s,t)) =
      ∑ t : I, operator χ A u (i,j) (s,t) * x (i,t) := by
  have h : (∑ t : I, operator χ A u (i,j) (s,t) * (x (i,t) - x (s,t))) = 0 := by
    calc
      _ = ((Fintype.card I : ℂ)⁻¹ * weight χ A u s i j) * residual χ A u x i s := by
        rw [residual,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [row_factor, mul_assoc]
      _ = 0 := by rw [all_rows hx,mul_zero]
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  exact (sub_eq_zero.mp h).symm

theorem fixed_of_valid (h : Balance χ A u) {x : I × I → ℂ}
    (hx : Valid χ A u x) : action χ A u x = x := by
  funext p
  rcases p with ⟨i,j⟩
  change (∑ a : I × I, operator χ A u (i,j) a * x a) = x (i,j)
  rw [Fintype.sum_prod_type]
  simp only [row_consequence hx]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,h.col]
  simp [ite_mul]

theorem valid_iff (h : Balance χ A u) (x : I × I → ℂ) :
    Valid χ A u x ↔ action χ A u x = x :=
  ⟨fixed_of_valid h,valid_of_fixed h⟩

end BHP3Rect.Rows
