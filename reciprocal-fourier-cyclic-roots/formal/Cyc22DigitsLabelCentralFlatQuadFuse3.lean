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

private theorem flame3_0 : fuseTest 3 (0 : Fin 13) := by decide +kernel

private theorem flame3_1 : fuseTest 3 (1 : Fin 13) := by decide +kernel

private theorem flame3_2 : fuseTest 3 (2 : Fin 13) := by decide +kernel

private theorem flame3_3 : fuseTest 3 (3 : Fin 13) := by decide +kernel

private theorem flame3_4 : fuseTest 3 (4 : Fin 13) := by decide +kernel

private theorem flame3_5 : fuseTest 3 (5 : Fin 13) := by decide +kernel

private theorem flame3_6 : fuseTest 3 (6 : Fin 13) := by decide +kernel

private theorem flame3_7 : fuseTest 3 (7 : Fin 13) := by decide +kernel

private theorem flame3_8 : fuseTest 3 (8 : Fin 13) := by decide +kernel

private theorem flame3_9 : fuseTest 3 (9 : Fin 13) := by decide +kernel

private theorem flame3_10 : fuseTest 3 (10 : Fin 13) := by decide +kernel

private theorem flame3_11 : fuseTest 3 (11 : Fin 13) := by decide +kernel

private theorem flame3_12 : fuseTest 3 (12 : Fin 13) := by decide +kernel

theorem flames3 (j : Fin 13) : fuseTest 3 j := by
  fin_cases j
  · exact flame3_0
  · exact flame3_1
  · exact flame3_2
  · exact flame3_3
  · exact flame3_4
  · exact flame3_5
  · exact flame3_6
  · exact flame3_7
  · exact flame3_8
  · exact flame3_9
  · exact flame3_10
  · exact flame3_11
  · exact flame3_12

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
