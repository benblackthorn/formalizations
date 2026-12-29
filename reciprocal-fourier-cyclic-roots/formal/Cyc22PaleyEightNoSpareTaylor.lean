module

public import Cyc22PaleyEightNoSparePair

import Mathlib.Algebra.BigOperators.NatAntidiagonal

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FiveCut

open CentralFold.QuadJets.Seven.Sixth

/-- Third coefficient of the Schur sequence of two moment triples. -/
abbrev cubic (A B : Triple) := schur A B 3

/-- Product of the exponential and the Schur coefficient packet. -/
abbrev termAt (A B : Triple) (x : F) := exponential x * packet (schur A B)

theorem term0 (A B : Triple) (x : F) : (termAt A B x).coeff 0 = 1 := by
  rw [termAt,Polynomial.mul_coeff_zero,(exponential_jet x).start,
    packet_get _ (by decide : 0 ≤ 6),schur,one_mul]

theorem term1 (A B : Triple) (x : F) : (termAt A B x).coeff 1 = x := by
  rw [termAt,Polynomial.mul_coeff_one,(exponential_jet x).start,(exponential_jet x).slope,
    packet_get _ (by decide : 0 ≤ 6),packet_get _ (by decide : 1 ≤ 6),schur,schur]
  ring

theorem term2 (A B : Triple) (x : F) :
    (termAt A B x).coeff 2 = x^2/2 + 7*A.q*B.q := by
  have u : Trio (packet (schur A B)) 1 0 (7*A.q*B.q) := by
    constructor
    · rw [packet_get _ (by decide : 0 ≤ 6),schur]
    · rw [packet_get _ (by decide : 1 ≤ 6),schur]
    rw [packet_get _ (by decide : 2 ≤ 6),schur]
  have s := ((exponential_jet x).mul u).second
  rw [termAt,s]
  ring

theorem term3 (A B : Triple) (x : F) :
    (termAt A B x).coeff 3 = x^3/6 + x*(7*A.q*B.q) + cubic A B := by
  rw [termAt,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    show 3-0 = 3 by rfl,show 3-1 = 2 by rfl,show 3-2 = 1 by rfl,show 3-3 = 0 by rfl]
  have e : (exponential x).coeff 3 = x^3 / 6 := by
    rw [exponential,packet_get _ (by decide : 3 ≤ 6)]
    rw [show (((3:ℕ).factorial : ℕ) : F) = 6 by decide]
  rw [(exponential_jet x).start,(exponential_jet x).slope,(exponential_jet x).second,e]
  simp only [packet_get (schur A B) (by decide : 3 ≤ 6),
    packet_get (schur A B) (by decide : 2 ≤ 6),
    packet_get (schur A B) (by decide : 1 ≤ 6),
    packet_get (schur A B) (by decide : 0 ≤ 6),cubic,schur]
  ring

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
