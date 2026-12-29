module

public import Cyc22SixSingleCubic

/-! Remove the quartic term before using the four actual roots. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- No choice of constants works for both neighbouring fifth powers. -/
theorem no_fixed_shift {k : F} (hk : k ≠ 0) {E : Finset F} (he : E.card = 4)
    (p r : F) (hf : ∀ t ∈ E, t^5 = p) (hg : ∀ t ∈ E, (k+t)^5 = r) : False := by
  have ha : -(10 : F) * k^3 ≠ 0 := mul_ne_zero
    (neg_ne_zero.mpr (by decide : (10 : F) ≠ 0)) (pow_ne_zero _ hk)
  apply cubic_four (b := -15*k^4) (c := p-r-9*k^5)
    (d := 3*k*p+2*k*r-2*k^6) ha he
  intro t ht
  calc
    _ = (t-2*k)*((k+t)^5-t^5+p-r) - 5*k*(t^5-p) := by ring
    _ = 0 := by rw [hf t ht, hg t ht]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
