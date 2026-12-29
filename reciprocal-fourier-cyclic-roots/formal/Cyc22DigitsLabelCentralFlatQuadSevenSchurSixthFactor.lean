module

public import Cyc22DigitsLabelCentralFlatQuadSevenSchurFifth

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
private theorem support6 (A B : Triple) :
    small A B 6 =
      ((entry A B 0 0 6 +
      entry A B 1 1 6 +
      entry A B 2 2 6 +
      entry A B 3 3 6) +
      (term A B 0 3 4 2 +
      (term A B 1 2 3 3 +
      term A B 1 2 4 2) +
      term A B 1 3 3 3 +
      (term A B 2 3 2 4 +
      term A B 2 3 3 3 +
      term A B 2 3 4 2))) := by
  simp (disch := decide) only [small,sumTerms,Finset.sum_range_succ,
    Finset.sum_range_zero,stationary,ite_eq_right,zero_add,add_zero]

set_option maxHeartbeats 1150000 in
theorem coefficient6 (A B : Triple) : small A B 6 = schur A B 6 := by
  let a := alpha A
  let b := beta A
  let c := A.e
  let d := alpha B
  let e := beta B
  let f := B.e
  let err : F := -8*a*c*e^2 - 10*a*c*d*f - 7*a*c*d^3 + 1*a^3*e^2 - 7*a^3*d*f -
      14*a^3*d^3 - 5*b^2*d*f - 66*b^2*e^2 - 1*b^2*d^3
  have he : small A B 6 = schur (pack a b c) (pack d e f) 6 + 11 * err := by
    rw [support6]
    simp (disch := decide) only [term,entry_read]
    change (((-2)*(a*(-c))*(d*(-f)) +
      (-5)*(a*(-c)+b^2)*(d*(-f)+e^2) +
      (-4)*(a^3+2*a*(-c)+b^2)*(d^3+2*d*(-f)+e^2) +
      (-5)*(a^3+2*a*(-c)+b^2)*(d^3+2*d*(-f)+e^2)) +
      (((-5)*((-c))*((-f)) * ((5)*(a)*(d)) -
        (-5)*((-c))*(0) * ((5)*(a)*(0))) +
      (((-5)*(b)*(e) * ((-2)*(b)*(e)) -
        (-5)*(b)*(d) * ((-2)*(b)*((-f)))) +
      ((-1)*((-c))*((-f)) * ((1)*(a)*(d)) -
        (-1)*((-c))*(e) * ((1)*(a)*(e)))) +
      ((-5)*(b)*(e) * ((-1)*(b)*(e)) -
        (-5)*(b)*(0) * ((-1)*(b)*(d*e))) +
      (((1)*(a)*(d) * ((3)*(a^2+(-c))*(d^2+(-f))) -
        (1)*(a)*(0) * ((3)*(a^2+(-c))*(2*d*e))) +
      ((-2)*(b)*(e) * ((-1)*(b)*(e)) -
        (-2)*(b)*(d) * ((-1)*(b)*(d^2+(-f)))) +
      ((-4)*(a^2+(-c))*(d^2+(-f)) * ((5)*(a)*(d)) -
        (-4)*(a^2+(-c))*(e) * ((5)*(a)*(e)))))) = _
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
