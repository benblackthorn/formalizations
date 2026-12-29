module

public import Cyc22PaleyReverseVandermonde

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

private theorem cube_sum (f g : F → F) (x y z : F) :
    cubePatch (fun i => f i + g i) 0 x y z = cubePatch f 0 x y z + cubePatch g 0 x y z := by
  unfold cubePatch
  ring

theorem alt_sum (f g : F → F) (x y z a b c : F) :
    altPatch (fun i => f i + g i) 0 x y z a b c =
      altPatch f 0 x y z a b c + altPatch g 0 x y z a b c := by
  simp only [altPatch,cube_sum]
  ring

theorem alt_scale (m : F) (f : F → F) (x y z a b c : F) :
    altPatch (fun i => m * f i) 0 x y z a b c = m * altPatch f 0 x y z a b c := by
  simp only [altPatch,cubePatch,mul_sub,mul_add]

theorem alt_translate (f : F → F) (s x y z a b c : F) :
    altPatch f s x y z a b c = altPatch (fun i => f (s+i)) 0 x y z a b c := by
  simp only [altPatch,cubePatch,zero_add]

theorem translate_six (s : F) : (fun t : F => (s+t)^6) =
    (fun t => s^6*t^0 + 6*s^5*t^1 + 15*s^4*t^2 + 20*s^3*t^3 + 15*s^2*t^4 +
      6*s*t^5 + t^6) := by
  funext t
  ring

theorem translate_seven (s : F) : (fun t : F => (s+t)^7) =
    (fun t => s^7*t^0 + 7*s^6*t^1 + 21*s^5*t^2 + 35*s^4*t^3 + 35*s^3*t^4 +
      21*s^2*t^5 + 7*s*t^6 + t^7) := by
  funext t
  ring

theorem translate_eight (s : F) : (fun t : F => (s+t)^8) =
    (fun t => s^8*t^0 + 8*s^7*t^1 + 28*s^6*t^2 + 56*s^5*t^3 + 70*s^4*t^4 +
      56*s^3*t^5 + 28*s^2*t^6 + 8*s*t^7 + t^8) := by
  funext t
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
