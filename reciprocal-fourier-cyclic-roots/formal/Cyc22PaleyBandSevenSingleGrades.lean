module

public import Cyc22PaleyBandSevenSingleAmplitude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

open Polynomial IntegralJet

variable {K H N : Keys} {u : IntegralDual K} {b : F[X]} {v : ↥H → F[X]}

theorem Packet.grade1 (P : Packet u H N b v) {r : ℕ} (hr : r < 5) :
    mixAt N b v r 1 +
      amp u r 1 * mixAt N b v (r+1) 0 = 0 := by
  have he := P.coefficient (r := r) (j := 1) hr (by decide)
  have hk : r < K.card := by rw [P.size]; exact hr
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    amp_zero hk,one_mul,Nat.add_zero,Nat.sub_zero] using he

theorem Packet.grade2 (P : Packet u H N b v) {r : ℕ} (hr : r < 5) :
    mixAt N b v r 2 +
      amp u r 1 * mixAt N b v (r+1) 1 +
      amp u r 2 * mixAt N b v (r+2) 0 = 0 := by
  have he := P.coefficient (r := r) (j := 2) hr (by decide)
  have hk : r < K.card := by rw [P.size]; exact hr
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    amp_zero hk,one_mul,Nat.add_zero,Nat.sub_zero] using he

theorem Packet.grade3 (P : Packet u H N b v) {r : ℕ} (hr : r < 5) :
    mixAt N b v r 3 +
      amp u r 1 * mixAt N b v (r+1) 2 +
      amp u r 2 * mixAt N b v (r+2) 1 +
      amp u r 3 * mixAt N b v (r+3) 0 = 0 := by
  have he := P.coefficient (r := r) (j := 3) hr (by decide)
  have hk : r < K.card := by rw [P.size]; exact hr
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    amp_zero hk,one_mul,Nat.add_zero,Nat.sub_zero] using he

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
