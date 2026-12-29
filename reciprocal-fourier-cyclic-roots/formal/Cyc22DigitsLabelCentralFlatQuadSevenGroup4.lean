module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay13
public import Cyc22DigitsLabelCentralFlatQuadSevenRay14
public import Cyc22DigitsLabelCentralFlatQuadSevenRay15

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

theorem settled4 : ∀ e ∈ bills 4, Paid (e.toSheet 4) e := by
  intro e he
  change e ∈ ({entry13,entry14,entry15} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact paid13
  · exact paid14
  · exact paid15

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
