module

public import Cyc22PaleyReverseOrders

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem cube_zero (x y z : F) : cubePatch (fun t => t^0) 0 x y z = 0 := by
  simp [cubePatch]

theorem cube_one (x y z : F) : cubePatch (fun t => t^1) 0 x y z = 0 := by
  unfold cubePatch
  ring

theorem cube_two (x y z : F) : cubePatch (fun t => t^2) 0 x y z = 0 := by
  unfold cubePatch
  ring

theorem cube_three (x y z : F) : cubePatch (fun t => t^3) 0 x y z = 6*x*y*z := by
  unfold cubePatch
  ring

theorem cube_four (x y z : F) : cubePatch (fun t => t^4) 0 x y z =
    12*x*y*z*(x+y+z) := by
  unfold cubePatch
  ring

theorem cube_five (x y z : F) : cubePatch (fun t => t^5) 0 x y z =
    x*y*z*(20*(x^2+y^2+z^2)+30*(x*y+x*z+y*z)) := by
  unfold cubePatch
  ring

theorem cube_six (x y z : F) : cubePatch (fun t => t^6) 0 x y z =
    x*y*z*(30*(x^3+y^3+z^3) +
      60*(x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y)+90*x*y*z) := by
  unfold cubePatch
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
