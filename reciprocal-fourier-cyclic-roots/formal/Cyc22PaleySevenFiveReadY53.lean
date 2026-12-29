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
theorem readY5_3 (P : ℕ → F) (h0 : P 0 = 5) (h1 : P 1 = 0) :
    (closeFive (winding P) point).read 3 = 1344 * P 2 + 188160 := by
  simp only [closeFive,outerBlock,east,innerBlock,skew,recur5,Pulse.add,
    Pulse.sub,Pulse.neg,Pulse.zero,Pulse.mul0,Pulse.mul1,Pulse.mul2,Pulse.mul3,
    h0,h1,pow_zero,pow_one,one_pow,zero_mul,mul_zero,add_zero,
    zero_add,zero_sub,sub_zero,neg_zero,mul_one,one_mul,sub_self]
  ring

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
