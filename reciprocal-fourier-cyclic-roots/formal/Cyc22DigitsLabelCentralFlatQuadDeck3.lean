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

private theorem card3_0 : cardTest 3 (0 : Fin 13) := by decide +kernel

private theorem card3_1 : cardTest 3 (1 : Fin 13) := by decide +kernel

private theorem card3_2 : cardTest 3 (2 : Fin 13) := by decide +kernel

private theorem card3_3 : cardTest 3 (3 : Fin 13) := by decide +kernel

private theorem card3_4 : cardTest 3 (4 : Fin 13) := by decide +kernel

private theorem card3_5 : cardTest 3 (5 : Fin 13) := by decide +kernel

private theorem card3_6 : cardTest 3 (6 : Fin 13) := by decide +kernel

private theorem card3_7 : cardTest 3 (7 : Fin 13) := by decide +kernel

private theorem card3_8 : cardTest 3 (8 : Fin 13) := by decide +kernel

private theorem card3_9 : cardTest 3 (9 : Fin 13) := by decide +kernel

private theorem card3_10 : cardTest 3 (10 : Fin 13) := by decide +kernel

private theorem card3_11 : cardTest 3 (11 : Fin 13) := by decide +kernel

private theorem card3_12 : cardTest 3 (12 : Fin 13) := by decide +kernel

theorem tickets3 (j : Fin 13) : cardTest 3 j := by
  fin_cases j
  · exact card3_0
  · exact card3_1
  · exact card3_2
  · exact card3_3
  · exact card3_4
  · exact card3_5
  · exact card3_6
  · exact card3_7
  · exact card3_8
  · exact card3_9
  · exact card3_10
  · exact card3_11
  · exact card3_12

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
