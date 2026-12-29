module

public import Cyc22DigitsLabelCentralFlatQuadSevenPortrait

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

theorem test01 : Fidelity tile01 (20524,110208) (false,true) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_⟩ <;> decide +kernel

theorem alone01 : Alone 0 := by decide +kernel

theorem test02 : Fidelity tile02 (112336,12120) (false,true) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_⟩ <;> decide +kernel

theorem alone02 : Alone 1 := by decide +kernel

theorem test03 : Fidelity tile03 (11508,112924) (false,true) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_⟩ <;> decide +kernel

theorem alone03 : Alone 2 := by decide +kernel

theorem test04 : Fidelity tile04 (92924,182608) (false,true) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_⟩ <;> decide +kernel

theorem alone04 : Alone 3 := by decide +kernel

theorem test05 : Fidelity tile05 (167324,164008) (false,true) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_⟩ <;> decide +kernel

theorem alone05 : Alone 4 := by decide +kernel

theorem test06 : Fidelity tile06 (167325,164009) (true,true) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_⟩ <;> decide +kernel

theorem alone06 : Alone 5 := by decide +kernel

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
