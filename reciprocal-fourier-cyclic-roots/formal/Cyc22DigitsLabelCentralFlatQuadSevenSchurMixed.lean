module

public import Cyc22DigitsLabelCentralFlatQuadSevenSchurCubic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth

set_option maxHeartbeats 650000 in
private theorem support4 (A B : Triple) :
    small A B 4 =
      ((entry A B 0 0 4 +
      entry A B 1 1 4 +
      entry A B 2 2 4 +
      entry A B 3 3 4) +
      term A B 2 3 2 2) := by
  simp (disch := decide) only [small,sumTerms,Finset.sum_range_succ,
    Finset.sum_range_zero,stationary,ite_eq_right,zero_add,add_zero]

set_option maxHeartbeats 550000 in
theorem coefficient4 (A B : Triple) : small A B 4 = schur A B 4 := by
  let a := alpha A
  let b := beta A
  let c := A.e
  let d := alpha B
  let e := beta B
  let f := B.e
  let err : F := -1*a^2*f - 4*a^2*d^2 - 1*c*f - 1*c*d^2
  have he : small A B 4 = schur (pack a b c) (pack d e f) 4 + 11 * err := by
    rw [support4]
    simp (disch := decide) only [term,entry_read]
    change (((-5)*((-c))*((-f)) +
      (-1)*((-c))*((-f)) +
      (-4)*(a^2+(-c))*(d^2+(-f)) +
      (3)*(a^2+(-c))*(d^2+(-f))) +
      ((1)*(a)*(d) * ((5)*(a)*(d)) -
        (1)*(a)*(0) * ((5)*(a)*(e)))) = _
    rw [schur]
    dsimp only [pack,err]
    ring
  have ha : pack a b c = A := pack_eq A
  have hb : pack d e f = B := pack_eq B
  rw [he,ha,hb,show (11:F) = 0 by decide,zero_mul,add_zero]

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
