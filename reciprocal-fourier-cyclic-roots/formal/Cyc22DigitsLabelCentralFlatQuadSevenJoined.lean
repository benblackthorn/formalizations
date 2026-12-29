module

public import Cyc22DigitsLabelCentralFlatQuadSevenBill
public import Cyc22DigitsLabelCentralFlatQuadSevenScarce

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

/-- The same reserved key, exchange and two signals, with no
relabelled proxy. The selected-key branch has a separate proof. -/
theorem neighbours_of_jets (jet : Low.Jets q) : Neighbours q := by
  intro Y T D J f A B w
  refine ⟨fun hk => Low.not_marked jet (Low.rows jet) f w hk,?_⟩
  intro j hj hh
  exact Low.defect_iff_neighbour jet (Low.rows jet) f w hj hh

/-- Once the upper count and the three coefficient gates
are proved, sector seven needs no further support hypothesis. -/
theorem sector_of_jets (hu : Upper q) (jet : Low.Jets q) :
    SectorCheck q 7 :=
  seven_join hu (neighbours_of_jets jet) (Low.visibility jet)

theorem dense_of_jets (hu : Upper q) (jet : Low.Jets q) :
    (c22ActualCanonicalDenseBalancedLabels q).card = 3968800 :=
  dense_join hu (neighbours_of_jets jet) (Low.visibility jet)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
