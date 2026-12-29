module

public import Cyc22DigitsLabelCentralFlatQuadBareTally
public import Cyc22DigitsLabelCentralFlatQuadSevenVisible

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

/-- The arithmetic reads cardinalities of ordered physical masks.
Both marginals and the joint count are forced by visibility. -/
theorem seven_price (hv : Visibility q) (f : Tariff) (z : ℤ) :
    (∑ p ∈ sectorMasks q 7, taggedPrice q f z p) =
      (((sectorMasks q 7).card : ℤ) - (defects q).card) * f (0,0) +
      (defects q).card * f (0,1) +
      (((sectorMasks q 7).card : ℤ) - 2 * (defects q).card) * z := by
  have hs := switch_sum (fun p => if lineBin q p = (0,1) then z else 0) q
  rw [Finset.sum_congr rfl (fun _ h => price_split hv h f z),
    Finset.sum_sub_distrib,Finset.sum_add_distrib,hs,tally_single,tally_single,
    Finset.sum_const,nsmul_eq_mul]
  ring

theorem seven_of_totals (hv : Visibility q) (hm : (sectorMasks q 7).card = 2371600)
    (hd : (defects q).card = 677600) : SectorCheck q 7 := by
  intro f z
  rw [seven_price hv,hm,hd]
  change _ = (1597200 + 96800) * f (0,0) + 0 * f (1,0) + 677600 * f (0,1) +
    0 * f (2,1) + (919600 + 96800) * z
  ring

/-- Dense cardinality alone does not need the proper-width counts. -/
theorem dense_of_totals (hv : Visibility q) (hm : (sectorMasks q 7).card = 2371600)
    (hd : (defects q).card = 677600) :
    (c22ActualCanonicalDenseBalancedLabels q).card = 3968800 := by
  obtain ⟨hh,hj⟩ := after_six (seven_of_totals hv hm hd)
  exact (mass_front hh).mpr hj

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
