module

public import Cyc22DigitsLabelCentralFlatQuadSevenFunded
public import Cyc22DigitsLabelCentralFlatQuadSevenJetInput
public import Cyc22DigitsLabelCentralFlatQuadSevenJoined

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

namespace Sixth

variable {q : C22ProjectiveRoot}

/-- The 49-seat bound uses the low-jet supplier, not any
assumption about the total or how support is distributed. -/
theorem upper_at_six (law : Law q) : Upper q :=
  upper_if_paid full_funding (Exterior.physical_jets q) law

theorem sector_at_six (law : Law q) : SectorCheck q 7 :=
  sector_of_jets (upper_at_six law) (Exterior.physical_jets q)

theorem dense_at_six (law : Law q) :
    (c22ActualCanonicalDenseBalancedLabels q).card = 3968800 :=
  dense_of_jets (upper_at_six law) (Exterior.physical_jets q)

/-- The two remaining proper-width inputs here supply only the
directed Euler calculation. They are not used for the dense set. -/
theorem original_at_six (law : Law q) (he : ElevenCounts q) (hb : FiveBands) :
    -(c22PhysicalProjectiveDecone q).projectiveRankEuler = (495308262856 : ℤ) ∧
      (c22ActualCanonicalDenseBalancedLabels q).card = 3968800 :=
  bridge_six (sector_at_six law) he hb

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
