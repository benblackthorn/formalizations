module

import BHP3RowsFixed
public import BHP3BucketRational
public import BHLinearDephase

import Mathlib.Data.Fintype.BigOperators

public section

/- Remove the stripe gauge on the ORIGINAL row and column indices.
This is an array subspace, not a space of gauge endomorphisms. -/
namespace BHP3Rect.Stack
open Rows Square Butson.LinearDephase

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {χ : Phase ℂ} {A : I → I → F}

theorem stripe_fixed (h : Balance χ A 1) (r c : I → ℂ) :
    action χ A 1 (fun p => r p.1 + c p.2) = fun p => r p.1 + c p.2 := by
  funext p
  rcases p with ⟨i,j⟩
  change (∑ a : I × I, operator χ A 1 (i,j) a * (r a.1 + c a.2)) = r i + c j
  simp only [mul_add,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul,h.row]
    simp [ite_mul]
  · rw [Fintype.sum_prod_type_right]
    simp only [← Finset.sum_mul,h.col]
    simp [ite_mul]

theorem gauge_in (h : Balance χ A 1) (σ : K →+* ℂ) :
    gauge I K ≤ tangent σ χ A := by
  intro X hX
  change ∃ r c : I → K, X = stripe r c at hX
  rcases hX with ⟨r,c,rfl⟩
  rw [tangent_iff,valid_iff h]
  change action χ A 1 (fun p => σ (r p.1 + c p.2)) = fun p => σ (r p.1 + c p.2)
  simp only [map_add]
  exact stripe_fixed h (fun i => σ (r i)) (fun j => σ (c j))

theorem dephase (h : Balance χ A 1) (σ : K →+* ℂ) (a : I) :
    Module.finrank K ↥(tangent σ χ A ⊓ anchored K a) =
      Module.finrank K (tangent σ χ A) - (2 * Fintype.card I - 1) := by
  let : Nonempty I := ⟨a⟩
  exact (tangent_finrank a (tangent σ χ A) (gauge_in h σ)).2

end BHP3Rect.Stack
