module

public import Cyc22PaleyEightNoSpareThreeMember
public import Cyc22PaleyEightNoSpareThreeUnique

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

namespace ThreeCut

open FiveCut FourCut

/-- The exact count on the actual ordered positive filter, prior to
deleting the children of the ten-column positive pairs. -/
theorem six_three_count (q : C22ProjectiveRoot) :
    ((positiveSites q 8 9).filter fun p =>
      majority p.1 = 4 ∧ doubles p.1 = 0 ∧ majority p.2 = 6 ∧ doubles p.2 = 3).card =
      24200 := by
  change (target q).card = _
  rw [image_eq,Finset.card_image_of_injective _ injective,Finset.card_univ,slot_count]

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
