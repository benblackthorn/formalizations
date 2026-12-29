module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay07
public import Cyc22DigitsLabelCentralFlatQuadSevenRay08
public import Cyc22DigitsLabelCentralFlatQuadSevenRay09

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

theorem settled2 : ∀ e ∈ bills 2, Paid (e.toSheet 2) e := by
  intro e he
  change e ∈ ({entry07,entry08,entry09} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact paid07
  · exact paid08
  · exact paid09

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
