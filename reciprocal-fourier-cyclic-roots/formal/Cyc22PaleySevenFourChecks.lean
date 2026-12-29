module

public import Cyc22PaleySevenFourWords
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

/-- Difference between the readings on the bright and dark lists. -/
abbrev firstScore (f : F → ℂ) (s : F) :=
  readAt f (bright s) - readAt f (dark s)

/-- Reading of the function on the short word. -/
abbrev secondScore (f : F → ℂ) (s : F) := readAt f (smallWord s)

theorem first_identity (f : F → ℂ) {s : F} (hs : s ∈ sixKeys) :
    firstScore f s + secondScore f s = ∑ i : F, f i := by
  rw [firstScore,secondScore,read_slots,read_slots,read_slots,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := congrArg (fun n : ℕ => (n : ℂ)) (large_check hs i)
  simp only [Nat.cast_add,Nat.cast_one] at h
  calc
    _ = ((tally i (bright s) : ℂ) + tally i (smallWord s) - tally i (dark s))*f i := by ring
    _ = _ := by rw [h]; ring

theorem second_identity (f : F → ℂ) {s : F} (hs : s ∈ normD) :
    firstScore f s - secondScore f s = -(∑ i : F, f i) := by
  rw [firstScore,secondScore,read_slots,read_slots,read_slots,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := congrArg (fun n : ℕ => (n : ℂ)) (small_check hs i)
  simp only [Nat.cast_add,Nat.cast_one] at h
  calc
    _ = ((tally i (bright s) : ℂ) - (tally i (dark s) + (tally i (smallWord s) : ℂ)))*f i :=
      by ring
    _ = _ := by rw [← h]; ring

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
