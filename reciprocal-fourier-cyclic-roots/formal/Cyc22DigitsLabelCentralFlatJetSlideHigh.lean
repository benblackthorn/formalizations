module

public import Cyc22DigitsLabelCentralFlatJetSlideLow

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {p n : Labels} {k a b : F} (h : Cycles p n k a b) (r : F)
include h

theorem Cycles.shift_five :
    4*(pw (slid p r) 5 - pw (slid n r) 5) = k*(40*r^2+5*a) := by
  calc
    _ = 4*(pw p 5-pw n 5) + 20*r*(pw p 4-pw n 4) + 40*r^2*(pw p 3-pw n 3) +
        40*r^3*(pw p 2-pw n 2) + 20*r^4*(total p-total n) := by
      unfold pw slid total
      ring
    _ = _ := by rw [h.five,h.four,h.diff,h.same,h.left,h.right]; ring

theorem Cycles.shift_six :
    2*(pw (slid p r) 6 - pw (slid n r) 6) = k*(40*r^3+15*r*a+6*b) := by
  calc
    _ = 2*(pw p 6-pw n 6) + 3*r*(4*(pw p 5-pw n 5)) + 30*r^2*(pw p 4-pw n 4) +
        40*r^3*(pw p 3-pw n 3) + 30*r^4*(pw p 2-pw n 2) + 12*r^5*(total p-total n) := by
      unfold pw slid total
      ring
    _ = _ := by rw [h.six,h.five,h.four,h.diff,h.same,h.left,h.right]; ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
