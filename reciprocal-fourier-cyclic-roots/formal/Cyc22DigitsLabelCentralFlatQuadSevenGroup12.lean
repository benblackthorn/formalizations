module

public import Cyc22DigitsLabelCentralFlatQuadSevenRay51
public import Cyc22DigitsLabelCentralFlatQuadSevenRay52
public import Cyc22DigitsLabelCentralFlatQuadSevenRay53
public import Cyc22DigitsLabelCentralFlatQuadSevenRay54
public import Cyc22DigitsLabelCentralFlatQuadSevenRay55
public import Cyc22DigitsLabelCentralFlatQuadSevenRay56
public import Cyc22DigitsLabelCentralFlatQuadSevenRay57
public import Cyc22DigitsLabelCentralFlatQuadSevenRay58
public import Cyc22DigitsLabelCentralFlatQuadSevenRay59
public import Cyc22DigitsLabelCentralFlatQuadSevenRay60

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

theorem settled12 : ∀ e ∈ bills 12, Paid (e.toSheet 12) e := by
  intro e he
  change e ∈ ({entry51,entry52,entry53,entry54,entry55,entry56,entry57,
    entry58,entry59,entry60} : Finset Entry) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paid51
  · exact paid52
  · exact paid53
  · exact paid54
  · exact paid55
  · exact paid56
  · exact paid57
  · exact paid58
  · exact paid59
  · exact paid60

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
