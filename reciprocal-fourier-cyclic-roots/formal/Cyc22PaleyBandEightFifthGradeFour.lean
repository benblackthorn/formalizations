module

public import Cyc22PaleyBandEightFifthOffset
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

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Polynomial IntegralJet

variable {K H N : Keys} {u : IntegralDual K} {b : F[X]} {v : ↥H → F[X]}

theorem fourth_coeff (P : Inlet u H N b v) {r j : ℕ}
    (hr : r < 4) (hj : j ≤ 4) :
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

theorem grade4 (P : Inlet u H N b v) {r : ℕ} (hr : r < 4) :
    mixAt N b v r 4 +
      amp u r 1 * mixAt N b v (r+1) 3 +
      amp u r 2 * mixAt N b v (r+2) 2 +
      amp u r 3 * mixAt N b v (r+3) 1 +
      amp u r 4 * mixAt N b v (r+4) 0 = 0 := by
  have he := fourth_coeff P (r := r) (j := 4) hr (by decide)
  have hk : r < K.card := by rw [P.size]; exact hr
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    amp_zero hk,one_mul,Nat.add_zero,Nat.sub_zero] using he

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
