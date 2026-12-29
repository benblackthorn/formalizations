module

public import Cyc22DigitsLabelCentralFlatJetLaws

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

theorem Cycles.shift_one : pw (slid p r) 1 - pw (slid n r) 1 = 0 := by
  calc
    _ = total p - total n := by unfold pw slid total; ring
    _ = 0 := by rw [h.left,h.right,sub_self]

theorem Cycles.shift_two : pw (slid p r) 2 - pw (slid n r) 2 = 0 := by
  calc
    _ = pw p 2 - pw n 2 + 2*r*(total p-total n) := by unfold pw slid total; ring
    _ = 0 := by rw [h.same,h.left,h.right]; ring

theorem Cycles.shift_three : pw (slid p r) 3 - pw (slid n r) 3 = k := by
  calc
    _ = pw p 3 - pw n 3 + 3*r*(pw p 2-pw n 2) + 3*r^2*(total p-total n) := by
      unfold pw slid total
      ring
    _ = k := by rw [h.diff,h.same,h.left,h.right]; ring

theorem Cycles.shift_four : pw (slid p r) 4 - pw (slid n r) 4 = 4*r*k := by
  calc
    _ = pw p 4 - pw n 4 + 4*r*(pw p 3-pw n 3) +
        6*r^2*(pw p 2-pw n 2) + 4*r^3*(total p-total n) := by
      unfold pw slid total
      ring
    _ = _ := by rw [h.four,h.diff,h.same,h.left,h.right]; ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
