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

theorem test07 : Fidelity tile07 (120208,118924) (false,true) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_⟩ <;> decide +kernel

theorem alone07 : Alone 6 := by decide +kernel

theorem test08 : Fidelity tile08 (28308,45724) (false,true) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_⟩ <;> decide +kernel

theorem alone08 : Alone 7 := by decide +kernel

theorem test09 : Fidelity tile09 (33121,40936) (true,true) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_⟩ <;> decide +kernel

theorem alone09 : Alone 8 := by decide +kernel

theorem test10 : Fidelity tile10 (46636,62620) (false,true) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_⟩ <;> decide +kernel

theorem alone10 : Alone 9 := by decide +kernel

theorem test11 : Fidelity tile11 (39124,35808) (false,true) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_⟩ <;> decide +kernel

theorem alone11 : Alone 10 := by decide +kernel

theorem test12 : Fidelity tile12 (39125,35809) (true,true) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_⟩ <;> decide +kernel

theorem alone12 : Alone 11 := by decide +kernel

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
