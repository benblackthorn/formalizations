module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay25
public import Cyc22DigitsLabelCentralFlatQuadSevenRay26
public import Cyc22DigitsLabelCentralFlatQuadSevenRay27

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

theorem settled8 : ∀ e ∈ bills 8, Paid (e.toSheet 8) e := by
  intro e he
  change e ∈ ({entry25,entry26,entry27} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact paid25
  · exact paid26
  · exact paid27

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
