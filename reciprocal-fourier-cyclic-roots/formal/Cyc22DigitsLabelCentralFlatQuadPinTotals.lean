module

public import Cyc22DigitsLabelCentralFlatQuadPinWeights
import Mathlib.Algebra.BigOperators.Fin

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

theorem puncture_value0 (f : Tariff) :
    pairedPrice f 0 = 6*f (2,1)+2*f (0,1)+8*f (0,0) := by
  change (∑ k : Fin 8, fusePrice f 0 k) = _
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (f (2,1)+f (0,0))+((f (2,1)+f (0,0))+((f (2,1)+f (0,0))+(
    (f (0,1)+f (0,0))+((f (2,1)+f (0,0))+((f (2,1)+f (0,0))+(
    (f (0,1)+f (0,0))+((f (2,1)+f (0,0))+(0)))))))) = _
  ring

theorem puncture_value1 (f : Tariff) :
    pairedPrice f 1 = 6*f (2,1)+6*f (0,0) := by
  change (∑ k : Fin 6, fusePrice f 1 k) = _
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (f (2,1)+f (0,0))+((f (2,1)+f (0,0))+((f (2,1)+f (0,0))+(
    (f (2,1)+f (0,0))+((f (2,1)+f (0,0))+((f (2,1)+f (0,0))+(0)))))) = _
  ring

theorem puncture_value2 (f : Tariff) :
    pairedPrice f 2 = 6*f (2,1)+6*f (0,0) := by
  change (∑ k : Fin 6, fusePrice f 2 k) = _
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (f (2,1)+f (0,0))+((f (2,1)+f (0,0))+((f (2,1)+f (0,0))+(
    (f (2,1)+f (0,0))+((f (2,1)+f (0,0))+((f (2,1)+f (0,0))+(0)))))) = _
  ring

theorem puncture_value3 (f : Tariff) :
    pairedPrice f 3 = 6*f (2,1)+7*f (0,1)+5*f (0,0)+8*f (1,0) := by
  change (∑ k : Fin 13, fusePrice f 3 k) = _
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (f (2,1)+f (0,0))+((f (2,1)+f (0,0))+((f (2,1)+f (0,0))+(
    (f (0,1)+f (0,0))+((f (2,1)+f (1,0))+((f (0,1)+f (1,0))+(
    (f (0,1)+f (1,0))+((f (0,1)+f (1,0))+((f (0,1)+f (1,0))+(
    (f (0,1)+f (1,0))+((f (2,1)+f (0,0))+((f (0,1)+f (1,0))+(
    (f (2,1)+f (1,0))+(0))))))))))))) = _
  ring

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
