module

public import Cyc22ReverseOverlapConvolution

/-! Read degrees one to four; the degree-zero difference is identically zero. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

theorem diff_zero (t u : F) : differenceAt t u 0 = 0 := by
  simp [differenceAt]

theorem diff_one (t u : F) : differenceAt t u 1 = t-u := by
  simp [differenceAt]

theorem diff_two (t u : F) : differenceAt t u 2 = (t^2-u^2)/2 := by
  rw [differenceAt, show ((2 : ℕ).factorial : F) = 2 by decide]

theorem diff_three (t u : F) : differenceAt t u 3 = (t^3-u^3)/6 := by
  rw [differenceAt, show ((3 : ℕ).factorial : F) = 6 by decide]

theorem diff_four (t u : F) : differenceAt t u 4 = (t^4-u^4)/24 := by
  rw [differenceAt, show ((4 : ℕ).factorial : F) = 24 by decide]

variable {Y D : Keys} {B : F → F[X]} {t u : F}

theorem Flat.one (f : Flat Y D B) (ht : t ∈ D) (hu : u ∈ D) :
    (t-u) * layer Y B 1 0 = 0 := by
  have h := f.layers ht hu (by decide : 1 ≤ 4)
  change (∑ j ∈ Finset.range (0+1+1),
    differenceAt t u j * layer Y B j (1-j)) = 0 at h
  rw [Finset.sum_range_succ] at h
  rw [Finset.sum_range_succ] at h
  simpa only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
    diff_zero, zero_mul, diff_one] using h

theorem Flat.two (f : Flat Y D B) (ht : t ∈ D) (hu : u ∈ D) :
    (t-u) * layer Y B 1 1 + (t^2-u^2)/2 * layer Y B 2 0 = 0 := by
  have h := f.layers ht hu (by decide : 2 ≤ 4)
  change (∑ j ∈ Finset.range (0+1+1+1),
    differenceAt t u j * layer Y B j (2-j)) = 0 at h
  rw [Finset.sum_range_succ] at h
  rw [Finset.sum_range_succ] at h
  rw [Finset.sum_range_succ] at h
  simpa only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
    diff_zero, zero_mul, diff_one, diff_two] using h

theorem Flat.three (f : Flat Y D B) (ht : t ∈ D) (hu : u ∈ D) :
    (t-u) * layer Y B 1 2 + (t^2-u^2)/2 * layer Y B 2 1 +
      (t^3-u^3)/6 * layer Y B 3 0 = 0 := by
  have h := f.layers ht hu (by decide : 3 ≤ 4)
  change (∑ j ∈ Finset.range (0+1+1+1+1),
    differenceAt t u j * layer Y B j (3-j)) = 0 at h
  rw [Finset.sum_range_succ] at h
  rw [Finset.sum_range_succ] at h
  rw [Finset.sum_range_succ] at h
  rw [Finset.sum_range_succ] at h
  simpa only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
    diff_zero, zero_mul, diff_one, diff_two, diff_three] using h

theorem Flat.four (f : Flat Y D B) (ht : t ∈ D) (hu : u ∈ D) :
    (t-u) * layer Y B 1 3 + (t^2-u^2)/2 * layer Y B 2 2 +
      (t^3-u^3)/6 * layer Y B 3 1 + (t^4-u^4)/24 * layer Y B 4 0 = 0 := by
  have h := f.layers ht hu (by decide : 4 ≤ 4)
  change (∑ j ∈ Finset.range (0+1+1+1+1+1),
    differenceAt t u j * layer Y B j (4-j)) = 0 at h
  rw [Finset.sum_range_succ] at h
  rw [Finset.sum_range_succ] at h
  rw [Finset.sum_range_succ] at h
  rw [Finset.sum_range_succ] at h
  rw [Finset.sum_range_succ] at h
  simpa only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
    diff_zero, zero_mul, diff_one, diff_two, diff_three, diff_four] using h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
