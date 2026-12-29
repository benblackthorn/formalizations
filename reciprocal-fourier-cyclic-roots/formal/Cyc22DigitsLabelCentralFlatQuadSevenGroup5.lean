module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay16
public import Cyc22DigitsLabelCentralFlatQuadSevenRay17
public import Cyc22DigitsLabelCentralFlatQuadSevenRay18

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

theorem settled5 : ∀ e ∈ bills 5, Paid (e.toSheet 5) e := by
  intro e he
  change e ∈ ({entry16,entry17,entry18} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact paid16
  · exact paid17
  · exact paid18

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
