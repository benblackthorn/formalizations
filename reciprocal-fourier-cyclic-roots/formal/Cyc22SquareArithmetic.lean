module

public import Cyc22SquarePositive
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Binomial multiplicity times the positive contribution at the given width. -/
@[expose] def rowWeight (h : ℕ) : ℤ := (Nat.choose 11 h : ℤ) * positiveRow h

theorem mirror_weight {h : ℕ} (hh : h ≤ 11) : rowWeight (11-h) = rowWeight h := by
  have hr : positiveRow (11-h) = positiveRow h := by
    unfold positiveRow
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [positiveTerm,Nat.sub_sub_self hh,and_comm,mul_comm]
  rw [rowWeight,rowWeight,Nat.choose_symm hh,hr]

private theorem twelve (f : ℕ → ℤ) :
    (∑ h ∈ Finset.range 12, f h) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [Finset.sum_range_succ f 11,Finset.sum_range_succ f 10,Finset.sum_range_succ f 9,
    Finset.sum_range_succ f 8,Finset.sum_range_succ f 7,Finset.sum_range_succ f 6,
    Finset.sum_range_succ f 5,Finset.sum_range_succ f 4,Finset.sum_range_succ f 3,
    Finset.sum_range_succ f 2,Finset.sum_range_succ f 1,Finset.sum_range_one]

/-- After symmetry there are fifteen active binomial products.
Use the proved descending-factorial identity, not Pascal recursion. -/
theorem positive_value : positiveBulk = 42833126336 := by
  have h₀ : rowWeight 0 = 0 := by
    unfold rowWeight positiveRow positiveTerm
    rw [Nat.choose_eq_fast_choose]; decide
  have h₁ : rowWeight 1 = 1847560 := by
    unfold rowWeight positiveRow positiveTerm
    rw [Nat.choose_eq_fast_choose]; decide
  have h₂ : rowWeight 2 = 52655460 := by
    unfold rowWeight positiveRow positiveTerm
    rw [Nat.choose_eq_fast_choose]; decide
  have h₃ : rowWeight 3 = 450808380 := by
    unfold rowWeight positiveRow positiveTerm
    rw [Nat.choose_eq_fast_choose]; decide
  have h₄ : rowWeight 4 = 1683650760 := by
    unfold rowWeight positiveRow positiveTerm
    rw [Nat.choose_eq_fast_choose]; decide
  have h₅ : rowWeight 5 = 3165178632 := by
    unfold rowWeight positiveRow positiveTerm
    rw [Nat.choose_eq_fast_choose]; decide
  have h₆ : rowWeight 6 = rowWeight 5 := mirror_weight (h := 5) (by decide)
  have h₇ : rowWeight 7 = rowWeight 4 := mirror_weight (h := 4) (by decide)
  have h₈ : rowWeight 8 = rowWeight 3 := mirror_weight (h := 3) (by decide)
  have h₉ : rowWeight 9 = rowWeight 2 := mirror_weight (h := 2) (by decide)
  have h₁₀ : rowWeight 10 = rowWeight 1 := mirror_weight (h := 1) (by decide)
  have h₁₁ : rowWeight 11 = rowWeight 0 := mirror_weight (h := 0) (by decide)
  change 4 * (∑ h ∈ Finset.range 12, rowWeight h) = _
  rw [twelve,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₀,h₁,h₂,h₃,h₄,h₅]; decide

theorem forced_signed_total :
    (∑ p : Masks, signedUnit p * (bothExcess p : ℤ)) = 42833126336 :=
  both_sum.trans positive_value

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
