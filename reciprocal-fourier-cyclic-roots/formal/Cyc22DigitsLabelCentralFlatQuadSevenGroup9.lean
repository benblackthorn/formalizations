module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay28
public import Cyc22DigitsLabelCentralFlatQuadSevenRay29
public import Cyc22DigitsLabelCentralFlatQuadSevenRay30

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

theorem settled9 : ∀ e ∈ bills 9, Paid (e.toSheet 9) e := by
  intro e he
  change e ∈ ({entry28,entry29,entry30} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact paid28
  · exact paid29
  · exact paid30

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
