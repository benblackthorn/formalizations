module

public import Cyc22PaleyBandSevenSingleSolitary
import Mathlib.Algebra.BigOperators.Ring.Finset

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

variable {q : C22ProjectiveRoot} {K H N : Keys}

/-- These data come from the four-low pivot on the same omitted set H.
The unknown coefficients are shared across all five divided-power rows. -/
structure Packet (u : IntegralDual K) (H N : Keys)
    (b : F[X]) (v : ↥H → F[X]) : Prop where
  size : K.card = 5
  unit : b.coeff 0 ≠ 0
  rows : ∀ r < 5, X^10 ∣ (∑ t ∈ N, normalRow u r t * b) +
    ∑ t : ↥H, normalRow u r t.val * v t

theorem recover_packet (hk : K.card = 5) (hh : H.card = 4)
    (a : Circuit q K H N) (u : IntegralDual K) :
    ∃ b v, Packet u H N b v := by
  obtain ⟨b,v,hb,hr⟩ := Table.lift_rows (four_low u hk hh N)
    (dephased_dependency a hk u) parameter_divisible
  refine ⟨b,v,hk,hb,?_⟩
  intro r h
  have ht := hr ⟨r,h⟩
  change X^10 ∣ b * atInt parameter (∑ t ∈ N, row u r t) +
    ∑ t : ↥H, atInt parameter (row u r t.val) * v t at ht
  rw [map_sum,mul_comm b,Finset.sum_mul] at ht
  simp only [normalRow,prepared,mul_assoc,← Finset.mul_sum,← mul_add]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ht _) _

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
