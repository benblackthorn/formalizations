module

public import Cyc22PaleySevenFiveEven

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

variable (q : C22ProjectiveRoot) (g : F)

theorem odd2_eval :
    oddWave q g 2 =
      oddWave q g 1 * ((evenWave q g 1)) := by
  have h := odd_next q g 1
  rw [show (1:F)+1 = 2 by decide,
    sub_self,
    odd_zero] at h
  rw [h]; ring

theorem odd3_eval :
    oddWave q g 3 =
      oddWave q g 1 * ((evenWave q g 1)^2-1) := by
  have h := odd_next q g 2
  rw [show (2:F)+1 = 3 by decide,
    show (2:F)-1 = 1 by decide,
    odd2_eval] at h
  rw [h]; ring

theorem odd4_eval :
    oddWave q g 4 =
      oddWave q g 1 * ((evenWave q g 1)^3-2*(evenWave q g 1)) := by
  have h := odd_next q g 3
  rw [show (3:F)+1 = 4 by decide,
    show (3:F)-1 = 2 by decide,
    odd3_eval,
    odd2_eval] at h
  rw [h]; ring

theorem odd5_eval :
    oddWave q g 5 =
      oddWave q g 1 * ((evenWave q g 1)^4-3*(evenWave q g 1)^2+1) := by
  have h := odd_next q g 4
  rw [show (4:F)+1 = 5 by decide,
    show (4:F)-1 = 3 by decide,
    odd4_eval,
    odd3_eval] at h
  rw [h]; ring

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
