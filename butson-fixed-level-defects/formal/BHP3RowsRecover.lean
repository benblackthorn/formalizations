module

public import BHP3RowsEntries

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- The weighted i-row of BX equals the weighted k-row of X.
Only the vertical probe is needed in this direction. -/
namespace BHP3Rect.Rows
open Square

variable {I : Type*} [Fintype I] [DecidableEq I]
  {χ : Phase ℂ} {A : I → I → F} {u : F}

theorem weighted_image (h : Balance χ A u) (x : I × I → ℂ) (i k : I) :
    (∑ j : I, weight χ A u i k j * action χ A u x (i,j)) =
      ∑ t : I, weight χ A u i k t * x (k,t) := by
  let B := operator χ A u
  change (∑ j : I, weight χ A u i k j * (∑ p : I × I, B (i,j) p * x p)) = _
  calc
    _ = ∑ p : I × I, ∑ j : I, weight χ A u i k j * (B (i,j) p * x p) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ p : I × I, (weight χ A u i k p.2 * x p) * (∑ j : I, B p (k,j)) := by
      apply Finset.sum_congr rfl
      rintro ⟨s,t⟩ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change weight χ A u i k j * (operator χ A u (i,j) (s,t) * x (s,t)) =
        (weight χ A u i k t * x (s,t)) * operator χ A u (s,t) (k,j)
      rw [← mul_assoc,swap_index]
      ring1
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      simp [B,h.row,mul_ite]

theorem valid_of_fixed (h : Balance χ A u) {x : I × I → ℂ}
    (hx : action χ A u x = x) : Valid χ A u x := by
  intro i k _
  have e := weighted_image h x i k
  rw [hx] at e
  simp only [residual,mul_sub,Finset.sum_sub_distrib,e,sub_self]

end BHP3Rect.Rows
