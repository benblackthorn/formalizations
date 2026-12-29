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

private theorem card1_0 : cardTest 1 (0 : Fin 6) := by decide +kernel

private theorem card1_1 : cardTest 1 (1 : Fin 6) := by decide +kernel

private theorem card1_2 : cardTest 1 (2 : Fin 6) := by decide +kernel

private theorem card1_3 : cardTest 1 (3 : Fin 6) := by decide +kernel

private theorem card1_4 : cardTest 1 (4 : Fin 6) := by decide +kernel

private theorem card1_5 : cardTest 1 (5 : Fin 6) := by decide +kernel

theorem tickets1 (j : Fin 6) : cardTest 1 j := by
  fin_cases j
  · exact card1_0
  · exact card1_1
  · exact card1_2
  · exact card1_3
  · exact card1_4
  · exact card1_5

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
