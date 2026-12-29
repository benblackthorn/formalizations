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

private theorem flame1_0 : fuseTest 1 (0 : Fin 6) := by decide +kernel

private theorem flame1_1 : fuseTest 1 (1 : Fin 6) := by decide +kernel

private theorem flame1_2 : fuseTest 1 (2 : Fin 6) := by decide +kernel

private theorem flame1_3 : fuseTest 1 (3 : Fin 6) := by decide +kernel

private theorem flame1_4 : fuseTest 1 (4 : Fin 6) := by decide +kernel

private theorem flame1_5 : fuseTest 1 (5 : Fin 6) := by decide +kernel

theorem flames1 (j : Fin 6) : fuseTest 1 j := by
  fin_cases j
  · exact flame1_0
  · exact flame1_1
  · exact flame1_2
  · exact flame1_3
  · exact flame1_4
  · exact flame1_5

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
