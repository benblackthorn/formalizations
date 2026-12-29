module

public import Cyc22DigitsLabelCentralFlatQuadSevenStrata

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

private theorem support0 (A B : Triple) :
    small A B 0 =
      1 := by
  simp (disch := decide) only [small,sumTerms,Finset.sum_range_succ,
    Finset.sum_range_zero,stationary,ite_eq_left,zero_add,add_zero]

theorem coefficient0 (A B : Triple) : small A B 0 = schur A B 0 := by
  rw [support0,schur]

private theorem support1 (A B : Triple) :
    small A B 1 =
      0 := by
  rw [small,ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
  simp (disch := decide) only [sumTerms,Finset.sum_range_succ,
    Finset.sum_range_zero,stationary,early_zero,add_zero]

theorem coefficient1 (A B : Triple) : small A B 1 = schur A B 1 := by
  rw [support1,schur]

private theorem support2 (A B : Triple) :
    small A B 2 =
      (entry A B 2 2 2 +
      entry A B 3 3 2) := by
  rw [small,ite_eq_right (by decide : (2 : ℕ) ≠ 0)]
  simp (disch := decide) only [sumTerms,Finset.sum_range_succ,
    Finset.sum_range_zero,stationary,early_zero,zero_add,add_zero]

set_option maxHeartbeats 550000 in
theorem coefficient2 (A B : Triple) : small A B 2 = schur A B 2 := by
  let a := alpha A
  let b := beta A
  let c := A.e
  let d := alpha B
  let e := beta B
  let f := B.e
  let err : F := -2*a*d
  have he : small A B 2 = schur (pack a b c) (pack d e f) 2 + 11 * err := by
    rw [support2]
    simp (disch := decide) only [entry_read]
    change ((1)*(a)*(d) +
      (5)*(a)*(d)) = _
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
