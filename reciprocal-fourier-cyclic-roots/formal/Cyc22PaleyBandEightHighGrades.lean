module

public import Cyc22PaleyBandEightHighLift
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open Polynomial IntegralJet

variable {K H N : Keys} {u : IntegralDual K} {b : F[X]} {v : ↥H → F[X]}

theorem Inlet.coefficient (P : Inlet u H N b v) {r j : ℕ}
    (hr : r < 4) (hj : j ≤ 3) :
    (∑ i ∈ Finset.range (j+1), amp u r i * mixAt N b v (r+i) (j-i)) = 0 := by
  have h := X_pow_dvd_iff.mp (P.rows r hr) j (by omega)
  have h₁ : r < K.card := by rw [P.size]; exact hr
  have h₂ : r+j < 11 := by omega
  rw [coeff_add,finsetSum_coeff,finsetSum_coeff] at h
  simp only [single_term h₁ h₂] at h
  calc
    _ = (∑ t ∈ N, ∑ i ∈ Finset.range (j+1),
          amp u r i * (t^(r+i) * b.coeff (j-i))) +
        ∑ t : ↥H, ∑ i ∈ Finset.range (j+1),
          amp u r i * (t.val^(r+i) * (v t).coeff (j-i)) := by
      simp only [mixAt,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
    _ = 0 := h

theorem Inlet.low (P : Inlet u H N b v) {r j : ℕ} (h : r+j < 4) :
    mixAt N b v r j = 0 := by
  have hh := P.coefficient (r := r) (j := j) (by omega) (by omega)
  have hr : r < K.card := by rw [P.size]; omega
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega : 0 < j+1))] at hh
  · simpa only [amp_zero hr,one_mul,Nat.add_zero,Nat.sub_zero] using hh
  · intro i hi hn
    have ht := Finset.mem_range.mp hi
    rw [amp_gap (show 0 < i by omega) (show r+i < K.card by rw [P.size]; omega),zero_mul]

theorem Inlet.grade1 (P : Inlet u H N b v) {r : ℕ} (hr : r < 4) :
    mixAt N b v r 1 +
      amp u r 1 * mixAt N b v (r+1) 0 = 0 := by
  have he := P.coefficient (r := r) (j := 1) hr (by decide)
  have hk : r < K.card := by rw [P.size]; exact hr
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    amp_zero hk,one_mul,Nat.add_zero,Nat.sub_zero] using he

theorem Inlet.grade2 (P : Inlet u H N b v) {r : ℕ} (hr : r < 4) :
    mixAt N b v r 2 +
      amp u r 1 * mixAt N b v (r+1) 1 +
      amp u r 2 * mixAt N b v (r+2) 0 = 0 := by
  have he := P.coefficient (r := r) (j := 2) hr (by decide)
  have hk : r < K.card := by rw [P.size]; exact hr
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    amp_zero hk,one_mul,Nat.add_zero,Nat.sub_zero] using he

theorem Inlet.grade3 (P : Inlet u H N b v) {r : ℕ} (hr : r < 4) :
    mixAt N b v r 3 +
      amp u r 1 * mixAt N b v (r+1) 2 +
      amp u r 2 * mixAt N b v (r+2) 1 +
      amp u r 3 * mixAt N b v (r+3) 0 = 0 := by
  have he := P.coefficient (r := r) (j := 3) hr (by decide)
  have hk : r < K.card := by rw [P.size]; exact hr
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    amp_zero hk,one_mul,Nat.add_zero,Nat.sub_zero] using he

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
