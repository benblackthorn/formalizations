module

public import Cyc22SquareTargets
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Each numeral check has only 23 signed integer summands and
no physical rank, support, mask, or oracle evaluation. -/
@[expose] def targetRow (m : ℕ) : ℤ :=
  ∑ n ∈ Finset.range 23, expected m n

private theorem row00 : targetRow 0 = 0 := by decide
private theorem row01 : targetRow 1 = 0 := by decide
private theorem row02 : targetRow 2 = 0 := by decide
private theorem row03 : targetRow 3 = 0 := by decide
private theorem row04 : targetRow 4 = 48400 := by decide
private theorem row05 : targetRow 5 = 0 := by decide
private theorem row06 : targetRow 6 = 1444740 := by decide
private theorem row07 : targetRow 7 = 1504272 := by decide
private theorem row08 : targetRow 8 = 11008580 := by decide
private theorem row09 : targetRow 9 = 8068280 := by decide
private theorem row10 : targetRow 10 = 27906472 := by decide
private theorem row11 : targetRow 11 = 16523760 := by decide
private theorem row12 : targetRow 12 = 27906472 := by decide
private theorem row13 : targetRow 13 = 8068280 := by decide
private theorem row14 : targetRow 14 = 11008580 := by decide
private theorem row15 : targetRow 15 = 1504272 := by decide
private theorem row16 : targetRow 16 = 1444740 := by decide
private theorem row17 : targetRow 17 = 0 := by decide
private theorem row18 : targetRow 18 = 48400 := by decide
private theorem row19 : targetRow 19 = 0 := by decide
private theorem row20 : targetRow 20 = 0 := by decide
private theorem row21 : targetRow 21 = 0 := by decide
private theorem row22 : targetRow 22 = 0 := by decide

theorem target_total : (∑ m ∈ Finset.range 23, targetRow m) = 116485248 := by
  rw [
    Finset.sum_range_succ targetRow 22,Finset.sum_range_succ targetRow 21,
    Finset.sum_range_succ targetRow 20,Finset.sum_range_succ targetRow 19,
    Finset.sum_range_succ targetRow 18,Finset.sum_range_succ targetRow 17,
    Finset.sum_range_succ targetRow 16,Finset.sum_range_succ targetRow 15,
    Finset.sum_range_succ targetRow 14,Finset.sum_range_succ targetRow 13,
    Finset.sum_range_succ targetRow 12,Finset.sum_range_succ targetRow 11,
    Finset.sum_range_succ targetRow 10,Finset.sum_range_succ targetRow 9,
    Finset.sum_range_succ targetRow 8,Finset.sum_range_succ targetRow 7,
    Finset.sum_range_succ targetRow 6,Finset.sum_range_succ targetRow 5,
    Finset.sum_range_succ targetRow 4,Finset.sum_range_succ targetRow 3,
    Finset.sum_range_succ targetRow 2,Finset.sum_range_succ targetRow 1,
    Finset.sum_range_one]
  rw [row00,row01,row02,row03,row04,row05,row06,row07]
  rw [row08,row09,row10,row11,row12,row13,row14,row15]
  rw [row16,row17,row18,row19,row20,row21,row22]; decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
