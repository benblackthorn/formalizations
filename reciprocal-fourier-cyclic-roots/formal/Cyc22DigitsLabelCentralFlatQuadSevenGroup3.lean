module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay10
public import Cyc22DigitsLabelCentralFlatQuadSevenRay11
public import Cyc22DigitsLabelCentralFlatQuadSevenRay12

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

theorem settled3 : ∀ e ∈ bills 3, Paid (e.toSheet 3) e := by
  intro e he
  change e ∈ ({entry10,entry11,entry12} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact paid10
  · exact paid11
  · exact paid12

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
