module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay22
public import Cyc22DigitsLabelCentralFlatQuadSevenRay23
public import Cyc22DigitsLabelCentralFlatQuadSevenRay24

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

theorem settled7 : ∀ e ∈ bills 7, Paid (e.toSheet 7) e := by
  intro e he
  change e ∈ ({entry22,entry23,entry24} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact paid22
  · exact paid23
  · exact paid24

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
