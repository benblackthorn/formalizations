module

public import Cyc22DigitsLabelCentralFlatQuadFuseRows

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

private theorem flame0_0 : fuseTest 0 (0 : Fin 8) := by decide +kernel

private theorem flame0_1 : fuseTest 0 (1 : Fin 8) := by decide +kernel

private theorem flame0_2 : fuseTest 0 (2 : Fin 8) := by decide +kernel

private theorem flame0_3 : fuseTest 0 (3 : Fin 8) := by decide +kernel

private theorem flame0_4 : fuseTest 0 (4 : Fin 8) := by decide +kernel

private theorem flame0_5 : fuseTest 0 (5 : Fin 8) := by decide +kernel

private theorem flame0_6 : fuseTest 0 (6 : Fin 8) := by decide +kernel

private theorem flame0_7 : fuseTest 0 (7 : Fin 8) := by decide +kernel

theorem flames0 (j : Fin 8) : fuseTest 0 j := by
  fin_cases j
  · exact flame0_0
  · exact flame0_1
  · exact flame0_2
  · exact flame0_3
  · exact flame0_4
  · exact flame0_5
  · exact flame0_6
  · exact flame0_7

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
