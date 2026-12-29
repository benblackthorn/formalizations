module

public import Cyc22SquareParadeDelete

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Panel.Parade

open Beacon

theorem erased_factor {q : ℂ} {U V : Shore} {y : Site} {w : Site → ℂ}
    (hit : y∈U) (nz : w y≠0)
    (law : ∀ j : ↥V,(∑ i∈U,w i*addr q i j.val)=0) :
    rowPlan U y w * block q (U.erase y) V=block q U V := by
  apply Matrix.ext
  intro i j
  change _=addr q i.val j.val
  by_cases eq : i.val=y
  · rw [restore_row w i j eq,erased_sum hit nz j (law j),eq]
  · exact stay_row w i j eq

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
