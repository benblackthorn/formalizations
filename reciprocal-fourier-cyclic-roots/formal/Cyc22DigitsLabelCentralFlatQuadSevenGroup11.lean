module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay41
public import Cyc22DigitsLabelCentralFlatQuadSevenRay42
public import Cyc22DigitsLabelCentralFlatQuadSevenRay43
public import Cyc22DigitsLabelCentralFlatQuadSevenRay44
public import Cyc22DigitsLabelCentralFlatQuadSevenRay45
public import Cyc22DigitsLabelCentralFlatQuadSevenRay46
public import Cyc22DigitsLabelCentralFlatQuadSevenRay47
public import Cyc22DigitsLabelCentralFlatQuadSevenRay48
public import Cyc22DigitsLabelCentralFlatQuadSevenRay49
public import Cyc22DigitsLabelCentralFlatQuadSevenRay50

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

theorem settled11 : ∀ e ∈ bills 11, Paid (e.toSheet 11) e := by
  intro e he
  change e ∈ ({entry41,entry42,entry43,entry44,entry45,entry46,entry47,
    entry48,entry49,entry50} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paid41
  · exact paid42
  · exact paid43
  · exact paid44
  · exact paid45
  · exact paid46
  · exact paid47
  · exact paid48
  · exact paid49
  · exact paid50

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
