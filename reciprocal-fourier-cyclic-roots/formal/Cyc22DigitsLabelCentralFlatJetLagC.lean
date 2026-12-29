module

public import Cyc22DigitsLabelCentralFlatJetLagCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

theorem lagR10 : rimValue 10 = rimLag 10 := by decide

theorem lagR11 : rimValue 11 = rimLag 11 := by decide

theorem lagR12 : rimValue 12 = rimLag 12 := by decide

theorem lagR13 : rimValue 13 = rimLag 13 := by decide

theorem lagB0 : bendValue 0 = 1 := by decide

theorem lagB1 : bendValue 1 = 1 := by decide

theorem lagD0 : delayValue true = -4 := by decide

theorem lagD1 : delayValue false = 1 := by decide

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
