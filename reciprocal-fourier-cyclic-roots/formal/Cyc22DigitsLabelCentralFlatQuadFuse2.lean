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

private theorem flame2_0 : fuseTest 2 (0 : Fin 6) := by decide +kernel

private theorem flame2_1 : fuseTest 2 (1 : Fin 6) := by decide +kernel

private theorem flame2_2 : fuseTest 2 (2 : Fin 6) := by decide +kernel

private theorem flame2_3 : fuseTest 2 (3 : Fin 6) := by decide +kernel

private theorem flame2_4 : fuseTest 2 (4 : Fin 6) := by decide +kernel

private theorem flame2_5 : fuseTest 2 (5 : Fin 6) := by decide +kernel

theorem flames2 (j : Fin 6) : fuseTest 2 j := by
  fin_cases j
  · exact flame2_0
  · exact flame2_1
  · exact flame2_2
  · exact flame2_3
  · exact flame2_4
  · exact flame2_5

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
