module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay31
public import Cyc22DigitsLabelCentralFlatQuadSevenRay32
public import Cyc22DigitsLabelCentralFlatQuadSevenRay33
public import Cyc22DigitsLabelCentralFlatQuadSevenRay34
public import Cyc22DigitsLabelCentralFlatQuadSevenRay35
public import Cyc22DigitsLabelCentralFlatQuadSevenRay36
public import Cyc22DigitsLabelCentralFlatQuadSevenRay37
public import Cyc22DigitsLabelCentralFlatQuadSevenRay38
public import Cyc22DigitsLabelCentralFlatQuadSevenRay39
public import Cyc22DigitsLabelCentralFlatQuadSevenRay40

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

theorem settled10 : ∀ e ∈ bills 10, Paid (e.toSheet 10) e := by
  intro e he
  change e ∈ ({entry31,entry32,entry33,entry34,entry35,entry36,entry37,
    entry38,entry39,entry40} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paid31
  · exact paid32
  · exact paid33
  · exact paid34
  · exact paid35
  · exact paid36
  · exact paid37
  · exact paid38
  · exact paid39
  · exact paid40

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
