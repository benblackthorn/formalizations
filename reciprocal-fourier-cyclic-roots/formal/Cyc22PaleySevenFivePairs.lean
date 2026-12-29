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

theorem even2_eval :
    evenWave q g 2 =
      (evenWave q g 1)^2-2 := by
  have h := even_next q g 1
  rw [show (1:F)+1 = 2 by decide,
    sub_self,
    even_zero] at h
  rw [h]; ring

theorem even3_eval :
    evenWave q g 3 =
      (evenWave q g 1)^3-3*(evenWave q g 1) := by
  have h := even_next q g 2
  rw [show (2:F)+1 = 3 by decide,
    show (2:F)-1 = 1 by decide,
    even2_eval] at h
  rw [h]; ring

theorem even4_eval :
    evenWave q g 4 =
      (evenWave q g 1)^4-4*(evenWave q g 1)^2+2 := by
  have h := even_next q g 3
  rw [show (3:F)+1 = 4 by decide,
    show (3:F)-1 = 2 by decide,
    even3_eval,
    even2_eval] at h
  rw [h]; ring

theorem even5_eval :
    evenWave q g 5 =
      (evenWave q g 1)^5 -
        5*(evenWave q g 1)^3+5*(evenWave q g 1) := by
  have h := even_next q g 4
  rw [show (4:F)+1 = 5 by decide,
    show (4:F)-1 = 3 by decide,
    even4_eval,
    even3_eval] at h
  rw [h]; ring

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
