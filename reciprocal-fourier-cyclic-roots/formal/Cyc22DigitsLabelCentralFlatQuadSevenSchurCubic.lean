module

public import Cyc22DigitsLabelCentralFlatQuadSevenSchurFirst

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

private theorem support3 (A B : Triple) :
    small A B 3 =
      (entry A B 1 1 3 +
      entry A B 2 2 3 +
      entry A B 3 3 3) := by
  rw [small,ite_eq_right (by decide : (3 : ℕ) ≠ 0)]
  simp (disch := decide) only [sumTerms,Finset.sum_range_succ,
    Finset.sum_range_zero,stationary,early_zero,zero_add,add_zero]

set_option maxHeartbeats 550000 in
theorem coefficient3 (A B : Triple) : small A B 3 = schur A B 3 := by
  let a := alpha A
  let b := beta A
  let c := A.e
  let d := alpha B
  let e := beta B
  let f := B.e
  let err : F := -4*b*e
  have he : small A B 3 = schur (pack a b c) (pack d e f) 3 + 11 * err := by
    rw [support3]
    simp (disch := decide) only [entry_read]
    change ((-5)*(b)*(e) +
      (-2)*(b)*(e) +
      (-1)*(b)*(e)) = _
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
