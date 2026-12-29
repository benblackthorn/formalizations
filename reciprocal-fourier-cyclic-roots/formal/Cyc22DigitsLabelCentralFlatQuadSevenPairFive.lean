module

public import Cyc22DigitsLabelCentralFlatQuadSevenPairTwo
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

theorem product3 (L M C D : Triple) :
    mutualPart L M C D 3 = fee L M (features C D) 3 := by
  rw [mutualPart,times,open_sum3]
  change
    schur L C 0 * schur M.reverse D 3 + schur L C 1 * schur M.reverse D 2 +
      schur L C 2 * schur M.reverse D 1 + schur L C 3 * schur M.reverse D 0 =
    L.u*(4*C.u) + M.u*(-4*D.u)
  simp only [schur]; ring

theorem charged3 (g : Sheet) (L M : Triple) (k : ℕ) :
    installment g L M k 3 = fee L M (panel g k) 3 := by
  simp only [installment,product3,fee,panel,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem product4 (L M C D : Triple) :
    mutualPart L M C D 4 = fee L M (features C D) 4 := by
  rw [mutualPart,times,open_sum4]
  change
    schur L C 0 * schur M.reverse D 4 + schur L C 1 * schur M.reverse D 3 +
      schur L C 2 * schur M.reverse D 2 + schur L C 3 * schur M.reverse D 1 +
      schur L C 4 * schur M.reverse D 0 =
    L.q^2*(3*C.q^2+3*C.e) + L.e*(3*C.q^2+4*C.e) + M.q^2*(3*D.q^2+3*D.e) +
      M.e*(3*D.q^2+4*D.e) + L.q*M.q*(49*C.q*D.q)
  simp only [schur]; ring

theorem charged4 (g : Sheet) (L M : Triple) (k : ℕ) :
    installment g L M k 4 = fee L M (panel g k) 4 := by
  simp only [installment,product4,fee,panel,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem product5 (L M C D : Triple) :
    mutualPart L M C D 5 = fee L M (features C D) 5 := by
  rw [mutualPart,times,open_sum5]
  change
    schur L C 0 * schur M.reverse D 5 + schur L C 1 * schur M.reverse D 4 +
      schur L C 2 * schur M.reverse D 3 + schur L C 3 * schur M.reverse D 2 +
      schur L C 4 * schur M.reverse D 1 + schur L C 5 * schur M.reverse D 0 =
    L.q*L.u*(9*C.q*C.u) + M.q*M.u*(-9*D.q*D.u) + L.q*M.u*(-28*C.q*D.u) +
      L.u*M.q*(28*C.u*D.q)
  simp only [schur]; ring

theorem charged5 (g : Sheet) (L M : Triple) (k : ℕ) :
    installment g L M k 5 = fee L M (panel g k) 5 := by
  simp only [installment,product5,fee,panel,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
