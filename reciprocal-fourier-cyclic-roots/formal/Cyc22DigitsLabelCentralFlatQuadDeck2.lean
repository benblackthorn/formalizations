module

public import Cyc22DigitsLabelCentralFlatQuadCards

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem card2_0 : cardTest 2 (0 : Fin 6) := by decide +kernel

private theorem card2_1 : cardTest 2 (1 : Fin 6) := by decide +kernel

private theorem card2_2 : cardTest 2 (2 : Fin 6) := by decide +kernel

private theorem card2_3 : cardTest 2 (3 : Fin 6) := by decide +kernel

private theorem card2_4 : cardTest 2 (4 : Fin 6) := by decide +kernel

private theorem card2_5 : cardTest 2 (5 : Fin 6) := by decide +kernel

theorem tickets2 (j : Fin 6) : cardTest 2 j := by
  fin_cases j
  · exact card2_0
  · exact card2_1
  · exact card2_2
  · exact card2_3
  · exact card2_4
  · exact card2_5

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
