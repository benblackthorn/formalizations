module

public import Cyc22PaleyEightNoSpareRepeatZeroCubic
public import Cyc22SevenSixExit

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

namespace Repeated

open FiveCut FourCut

/-- Exact repeated-frequency obstruction in the original ordered
positive set, before any ten-column deletion. -/
theorem no_six_repeated (q : C22ProjectiveRoot) : SevenOne.NoSixRepeated q := by
  intro U V p m u v
  obtain ⟨X,Y,C,D,h⟩ := actual p m u v
  obtain ⟨_,_,_,_,_,f⟩ := h.normalize
  exact f.impossible

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
