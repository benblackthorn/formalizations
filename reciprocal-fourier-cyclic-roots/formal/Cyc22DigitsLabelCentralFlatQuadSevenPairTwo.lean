module

public import Cyc22DigitsLabelCentralFlatQuadSevenSegments
import Mathlib.Algebra.BigOperators.Ring.Finset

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

namespace Sixth

theorem product0 (L M C D : Triple) :
    mutualPart L M C D 0 = fee L M (features C D) 0 := by
  rw [mutualPart,times,open_sum0]
  change
    schur L C 0 * schur M.reverse D 0 =
    1
  simp only [schur]; ring

theorem charged0 (g : Sheet) (L M : Triple) (k : ℕ) :
    installment g L M k 0 = fee L M (panel g k) 0 := by
  simp only [installment,product0,fee,panel]

theorem product1 (L M C D : Triple) :
    mutualPart L M C D 1 = fee L M (features C D) 1 := by
  rw [mutualPart,times,open_sum1]
  change
    schur L C 0 * schur M.reverse D 1 + schur L C 1 * schur M.reverse D 0 =
    0
  simp only [schur]; ring

theorem charged1 (g : Sheet) (L M : Triple) (k : ℕ) :
    installment g L M k 1 = fee L M (panel g k) 1 := by
  simp [installment,product1,fee]

theorem product2 (L M C D : Triple) :
    mutualPart L M C D 2 = fee L M (features C D) 2 := by
  rw [mutualPart,times,open_sum2]
  change
    schur L C 0 * schur M.reverse D 2 + schur L C 1 * schur M.reverse D 1 +
      schur L C 2 * schur M.reverse D 0 =
    L.q*(7*C.q) + M.q*(7*D.q)
  simp only [schur]; ring

theorem charged2 (g : Sheet) (L M : Triple) (k : ℕ) :
    installment g L M k 2 = fee L M (panel g k) 2 := by
  simp only [installment,product2,fee,panel,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
