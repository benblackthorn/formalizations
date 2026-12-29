module

public import Cyc22PaleyReverseLow

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable (x y z a b c : F)

theorem alt_zero : altPatch (fun t => t^0) 0 x y z a b c = 0 := by
  simp only [altPatch,cube_zero,sub_self,zero_add]

theorem alt_one : altPatch (fun t => t^1) 0 x y z a b c = 0 := by
  simp only [altPatch,cube_one,sub_self,zero_add]

theorem alt_two : altPatch (fun t => t^2) 0 x y z a b c = 0 := by
  simp only [altPatch,cube_two,sub_self,zero_add]

theorem alt_three : altPatch (fun t => t^3) 0 x y z a b c = 0 := by
  simp only [altPatch,cube_three]
  ring

theorem alt_four : altPatch (fun t => t^4) 0 x y z a b c = 0 := by
  simp only [altPatch,cube_four]
  ring

theorem alt_five : altPatch (fun t => t^5) 0 x y z a b c = 0 := by
  simp only [altPatch,cube_five]
  ring

/-- Sixth *power* moment, without dividing by the sixth factorial. -/
theorem alt_six : altPatch (fun t => t^6) 0 x y z a b c =
    60*x*y*z*(y-x)*(z-x)*(z-y)*a*b*c*(b-a)*(c-a)*(c-b) := by
  simp only [altPatch,cube_six]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
