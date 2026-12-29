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

private theorem card0_0 : cardTest 0 (0 : Fin 8) := by decide +kernel

private theorem card0_1 : cardTest 0 (1 : Fin 8) := by decide +kernel

private theorem card0_2 : cardTest 0 (2 : Fin 8) := by decide +kernel

private theorem card0_3 : cardTest 0 (3 : Fin 8) := by decide +kernel

private theorem card0_4 : cardTest 0 (4 : Fin 8) := by decide +kernel

private theorem card0_5 : cardTest 0 (5 : Fin 8) := by decide +kernel

private theorem card0_6 : cardTest 0 (6 : Fin 8) := by decide +kernel

private theorem card0_7 : cardTest 0 (7 : Fin 8) := by decide +kernel

theorem tickets0 (j : Fin 8) : cardTest 0 j := by
  fin_cases j
  · exact card0_0
  · exact card0_1
  · exact card0_2
  · exact card0_3
  · exact card0_4
  · exact card0_5
  · exact card0_6
  · exact card0_7

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
