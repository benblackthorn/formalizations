module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay61
public import Cyc22DigitsLabelCentralFlatQuadSevenRay62
public import Cyc22DigitsLabelCentralFlatQuadSevenRay63
public import Cyc22DigitsLabelCentralFlatQuadSevenRay64
public import Cyc22DigitsLabelCentralFlatQuadSevenRay65
public import Cyc22DigitsLabelCentralFlatQuadSevenRay66
public import Cyc22DigitsLabelCentralFlatQuadSevenRay67
public import Cyc22DigitsLabelCentralFlatQuadSevenRay68
public import Cyc22DigitsLabelCentralFlatQuadSevenRay69
public import Cyc22DigitsLabelCentralFlatQuadSevenRay70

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

theorem settled13 : ∀ e ∈ bills 13, Paid (e.toSheet 13) e := by
  intro e he
  change e ∈ ({entry61,entry62,entry63,entry64,entry65,entry66,entry67,
    entry68,entry69,entry70} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paid61
  · exact paid62
  · exact paid63
  · exact paid64
  · exact paid65
  · exact paid66
  · exact paid67
  · exact paid68
  · exact paid69
  · exact paid70

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
