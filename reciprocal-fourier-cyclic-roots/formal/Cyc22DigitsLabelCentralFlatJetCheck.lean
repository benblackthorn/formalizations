module

public import Cyc22DigitsLabelCentralFlatJetRead

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- This is the exact point at which the no-double
translation may be dropped. -/
theorem unshift {y t : Labels} (h : mean y = mean t) (a : Labels) :
    driftPhase y t a a = 0 := by rw [driftPhase,phase,phase,h,sub_self]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
