module

public import Cyc22PaleyEightNoSpareScaled

import Mathlib.Algebra.BigOperators.Ring.Finset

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

variable {t : Quartet} {m : CentralFold.TripleJets.Labels} {h : F} {Y : Keys}

theorem second_read (e : agrees Y t m h) (a : powerAt Y m 0 = 0)
    (b : powerAt Y m 1 = 0) :
    secondLaw h (curvature t) (powerAt Y m 2) := by
  have k := congrArg (fun z : F => 4*z) (e 2 (by decide))
  change 4 * (∑ x ∈ Y, (polyAt t m h x).coeff 2) = 4 * 0 at k
  rw [Finset.mul_sum,mul_zero] at k
  simp only [scale_two,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum] at k
  simp only [powerAt,pow_zero,pow_one,one_mul] at a b
  rw [a,b,mul_zero,mul_zero,sub_zero,add_zero] at k
  exact k

theorem third_read (e : agrees Y t m h) (b : powerAt Y m 1 = 0) :
    thirdLaw h (curvature t) (center3 m) (powerAt Y m 2) (powerAt Y m 3)
      (∑ x ∈ Y, driftTerm t m x) := by
  have k := congrArg (fun z : F => 12*z) (e 3 (by decide))
  change 12 * (∑ x ∈ Y, (polyAt t m h x).coeff 3) = 12 * 0 at k
  rw [Finset.mul_sum,mul_zero] at k
  simp only [scale_three,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum] at k
  simp only [powerAt,pow_one] at b
  rw [b,mul_zero,add_zero] at k
  exact k

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
