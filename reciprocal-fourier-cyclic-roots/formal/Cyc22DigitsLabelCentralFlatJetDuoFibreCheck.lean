module

public import Cyc22DigitsLabelCentralFlatJetDuoRebase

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

/-- Ordered delayed split A at the original shifted frequency
labels. The two vanishing moments do not extend to the next
even jet. -/
theorem delayed_aperture :
    Duo 9 2 10 1 shiftNeg ∧
    positiveKeys 9 2 10 1 shiftNeg = shiftPos ∧
    singletonMoment shiftNeg 9 2 10 1 0 = 0 ∧
    singletonMoment shiftNeg 9 2 10 1 1 = 0 ∧
    singletonMoment shiftNeg 9 2 10 1 2 = -1 ∧
    singletonMoment shiftNeg 9 2 10 1 3 = 0 ∧
    singletonMoment shiftNeg 9 2 10 1 4 = -3 := by
  refine ⟨?_,?_⟩
  · constructor <;> decide
  decide

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
