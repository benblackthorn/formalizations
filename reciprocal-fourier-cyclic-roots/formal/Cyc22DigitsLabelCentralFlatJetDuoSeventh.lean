module

public import Cyc22DigitsLabelCentralFlatJetDuoIntegral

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

variable {p n : Labels} {k a b : F}

theorem seventh_plane {x : Labels} (h : total x = 0) :
    12*pw x 7 = 7*(pw x 2)^2*pw x 3 := by
  rw [plane_of_total h]
  simp [plane,pw]
  ring

theorem Cycles.seven (h : Cycles p n k a b) :
    16*(pw p 7-pw n 7) = 21*k*a^2 := by
  apply mul_left_cancel₀ (by decide : (3 : F) ≠ 0)
  calc
    _ = 4*(12*pw p 7-12*pw n 7) := by ring
    _ = 7*(2*pw p 2)^2*(pw p 3-pw n 3) := by
      rw [seventh_plane h.left,seventh_plane h.right,← h.same]
      ring
    _ = _ := by rw [h.twice,h.diff]; ring

/-- Seventh moment expression in the three lower parameters and the scale. -/
abbrev sevenMoment (k r s t : F) := k*(21*s^2+336*r*t+420*r^2*s+560*r^4)

theorem Cycles.shift_seven (h : Cycles p n k a b) (r : F) :
    16*(pw (slid p r) 7 - pw (slid n r) 7) = sevenMoment k r a b := by
  calc
    _ = 16*(pw p 7-pw n 7) + 112*r*(pw p 6-pw n 6) +
        84*r^2*(4*(pw p 5-pw n 5)) + 560*r^3*(pw p 4-pw n 4) +
        560*r^4*(pw p 3-pw n 3) + 336*r^5*(pw p 2-pw n 2) +
        112*r^6*(total p-total n) := by unfold pw slid total; ring
    _ = _ := by
      rw [h.seven,h.six,h.five,h.four,h.diff,h.same,h.left,h.right]
      unfold sevenMoment
      ring

theorem row_seven (y x : Labels) :
    16*sample (rowAt y x) 7 =
      sevenMoment (3*vdm y*vdm x) (phase y x) (sqr y*sqr x) (cub y*cub x) := by
  rw [row_sample]
  exact (full_cycles y x).shift_seven _

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
