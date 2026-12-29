module

public import Cyc22DigitsLabelCentralFlatQuadSevenAtSix
public import Cyc22PaleyAdjacentFold

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open TripleJets
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot}

/-- Import the existing eight exact widths and the three adjacent
remainders. No cardinality from the central calculation occurs here. -/
theorem eleven_of_three (h : ThreeAdjacentCounts q) : ElevenCounts q :=
  eleven_of_ten (ten_of_nine (nine_of_eight (eight_of_seven (seven_of_five
    (five_other_of_adjacent (four_of_three_adjacent h))))))

theorem eleven_of_filters (h : AdjFold.Input q) : ElevenCounts q :=
  eleven_of_three (AdjFold.remaining h)

/-- The nine/ten split still counts original ordered masks,
not collapsed cells. The seven filters and five separate diagonal
bands are all needed before using this implication. -/
theorem directed_at_six (law : Law q) (h : AdjFold.Input q) (hb : FiveBands) :
    -(c22PhysicalProjectiveDecone q).projectiveRankEuler = (495308262856 : ℤ) ∧
      (c22ActualCanonicalDenseBalancedLabels q).card = 3968800 :=
  original_at_six law (eleven_of_filters h) hb

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
