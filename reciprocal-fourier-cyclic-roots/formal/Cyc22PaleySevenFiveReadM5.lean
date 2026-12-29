module

public import Cyc22PaleySevenFiveUnroll

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

set_option maxHeartbeats 1400000 in
theorem readM_5 (P : ℕ → F) (h0 : P 0 = 5) (h1 : P 1 = 0) (h2 : P 2 = -1)
    (h3 : P 3 = 0) :
    (west (winding P) point 0).read 5 = 80 * P 4 + 1460 := by
  simp only [west,skew,recur5,Pulse.add,Pulse.sub,Pulse.neg,Pulse.zero,
    Pulse.mul0,Pulse.mul1,Pulse.mul2,Pulse.mul3,Pulse.mul4,Pulse.mul5,
    h0,h1,h2,h3,pow_zero,pow_one,one_pow,zero_mul,mul_zero,add_zero,
    zero_add,sub_zero,neg_zero,mul_one,one_mul,sub_self]
  ring

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
