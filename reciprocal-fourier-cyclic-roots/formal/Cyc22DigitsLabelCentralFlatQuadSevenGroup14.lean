module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay71
public import Cyc22DigitsLabelCentralFlatQuadSevenRay72
public import Cyc22DigitsLabelCentralFlatQuadSevenRay73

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

theorem settled14 : ∀ e ∈ bills 14, Paid (e.toSheet 14) e := by
  intro e he
  change e ∈ ({entry71,entry72,entry73} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact paid71
  · exact paid72
  · exact paid73

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
