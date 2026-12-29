module

public import Cyc22DigitsLabelCentralFlatQuadSevenAtSix
public import Cyc22DigitsLabelCentralFlatQuadSevenSchurInput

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

/-- The dense label count of the original order-22 decone.
No input concerning the signed Euler characteristic is needed. -/
theorem physical_mass (q : C22ProjectiveRoot) :
    (c22ActualCanonicalDenseBalancedLabels q).card = 3968800 :=
  dense_at_six (Exterior.sixth q)

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
