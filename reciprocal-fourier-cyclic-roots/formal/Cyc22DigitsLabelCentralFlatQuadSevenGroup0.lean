module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay01
public import Cyc22DigitsLabelCentralFlatQuadSevenRay02
public import Cyc22DigitsLabelCentralFlatQuadSevenRay03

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

theorem settled0 : ∀ e ∈ bills 0, Paid (e.toSheet 0) e := by
  intro e he
  change e ∈ ({entry01,entry02,entry03} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact paid01
  · exact paid02
  · exact paid03

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
