module

public import Cyc22DigitsLabelCentralFlatQuadSevenPairFive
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

theorem product6 (L M C D : Triple) :
    mutualPart L M C D 6 = fee L M (features C D) 6 := by
  rw [mutualPart,times,open_sum6]
  change
    schur L C 0 * schur M.reverse D 6 + schur L C 1 * schur M.reverse D 5 +
      schur L C 2 * schur M.reverse D 4 + schur L C 3 * schur M.reverse D 3 +
      schur L C 4 * schur M.reverse D 2 + schur L C 5 * schur M.reverse D 1 +
      schur L C 6 * schur M.reverse D 0 =
    L.q^3*(2*C.q^3+7*C.q*C.e) + L.u^2*(9*C.u^2+5*C.q*C.e) +
      L.q*L.e*(7*C.q^3+5*C.u^2+6*C.q*C.e) + M.q^3*(2*D.q^3+7*D.q*D.e) +
      M.u^2*(9*D.u^2+5*D.q*D.e) + M.q*M.e*(7*D.q^3+5*D.u^2+6*D.q*D.e) +
      L.q*M.q^2*(7*C.q*(3*D.q^2+3*D.e)) + L.q*M.e*(7*C.q*(3*D.q^2+4*D.e)) +
      L.q^2*M.q*(7*D.q*(3*C.q^2+3*C.e)) + L.e*M.q*(7*D.q*(3*C.q^2+4*C.e)) +
      L.u*M.u*(-16*C.u*D.u)
  simp only [schur]; ring

theorem charged6 (g : Sheet) (L M : Triple) (k : ℕ) :
    installment g L M k 6 = fee L M (panel g k) 6 := by
  simp only [installment,product6,fee,panel,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
