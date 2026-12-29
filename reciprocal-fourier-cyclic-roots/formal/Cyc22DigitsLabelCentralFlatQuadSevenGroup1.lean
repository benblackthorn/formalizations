module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay04
public import Cyc22DigitsLabelCentralFlatQuadSevenRay05
public import Cyc22DigitsLabelCentralFlatQuadSevenRay06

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

theorem settled1 : ∀ e ∈ bills 1, Paid (e.toSheet 1) e := by
  intro e he
  change e ∈ ({entry04,entry05,entry06} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact paid04
  · exact paid05
  · exact paid06

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
