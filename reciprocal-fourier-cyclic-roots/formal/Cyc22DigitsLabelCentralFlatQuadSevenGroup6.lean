module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay19
public import Cyc22DigitsLabelCentralFlatQuadSevenRay20
public import Cyc22DigitsLabelCentralFlatQuadSevenRay21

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

theorem settled6 : ∀ e ∈ bills 6, Paid (e.toSheet 6) e := by
  intro e he
  change e ∈ ({entry19,entry20,entry21} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact paid19
  · exact paid20
  · exact paid21

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
