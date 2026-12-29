module

public import Cyc22PaleyBandSixUpperRules
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

variable {M : Keys} {m a b c d : F}

theorem quintic_recurrence (u : IntegralDual M) (w : Weights) (h : Quintic M m a b c d)
    (k n : ℕ) (hn : 5 ≤ n) :
    power u w k n = m * power u w k (n-1) - a * power u w k (n-2) -
      b * power u w k (n-3) - c * power u w k (n-4) - d * power u w k (n-5) := by
  simp only [power_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  calc
    _ = massRow u w k x * (x^5 * x^(n-5)) := by
      rw [← pow_add,show 5+(n-5)=n by omega]
    _ = _ := by
      rw [h x hx,show n-1 = 4+(n-5) by omega,
        show n-2 = 3+(n-5) by omega,
        show n-3 = 2+(n-5) by omega,
        show n-4 = 1+(n-5) by omega]
      simp only [pow_add]
      ring

theorem rule_five (u : IntegralDual M) (w : Weights) (hm : M.card = 5)
    (h : Quintic M m a b c d) : FiveRule (pick u w) m a b c d := by
  refine ⟨stop_of u w hm,?_⟩
  intro j hj n hn hs
  have he : n < 11 := by omega
  have hr : n < M.card+j := by omega
  rw [unpaid u w he,quintic_recurrence u w h _ n hn,
    calibrated u w (d := 1) he hr (by omega),
    calibrated u w (d := 2) he hr (by omega),
    calibrated u w (d := 3) he hr (by omega),
    calibrated u w (d := 4) he hr (by omega),
    calibrated u w (d := 5) he hr (by omega)]

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
