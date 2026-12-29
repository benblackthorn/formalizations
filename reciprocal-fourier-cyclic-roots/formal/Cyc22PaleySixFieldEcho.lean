module

public import Cyc22PaleySixFieldBeam

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Pair of probe samples at opposite radii. -/
@[expose] def echo (q : C22ProjectiveRoot) (A : Signal) (h d w r : F) : ℂ :=
  sample q A h d w r + sample q A h d w (-r)

theorem echo_read {A : Signal} {M : Keys} {w a b : F} (ha : Within M A)
    (hs : Separate a b) (he : recentre w M = {0,a,-a,b,-b})
    (q : C22ProjectiveRoot) (h d r : F) :
    echo q A h d w r =
      2*beam q A h w 0 + (beam q A h w a + beam q A h w (-a))*J q (r*(d*a)) +
        (beam q A h w b + beam q A h w (-b))*J q (r*(d*b)) := by
  rw [echo,sample_five ha hs he,sample_five ha hs he]
  simp only [J,neg_mul,neg_neg]
  ring

variable {q : C22ProjectiveRoot} {A B : Signal} {M : Keys} {w h d : F}
  (g : ChannelsAt q M {w} (outer h d) (inner h d) A B)

include g

theorem echo_inner (r : F) (hr : r ∈ ({0,1,-1} : Keys)) (hu : -r ∈ ({0,1,-1} : Keys)) :
    echo q A h d w r = 2*fiveAmp q B h w := by
  have hi : h+r*d ∈ inner h d := arc_mem _ _ hr
  have hj : h+(-r)*d ∈ inner h d := arc_mem _ _ hu
  rw [echo,sample,sample,g.five_minus w _ hi,g.five_minus w _ hj]
  simp only [sub_self,zero_mul,capWave_zero,mul_one]
  ring

theorem echo_outer (r : F) (hr : r ∈ ({3,-3,5,-5} : Keys)) (hu : -r ∈ ({3,-3,5,-5} : Keys)) :
    echo q A h d w r = -(2*fiveAmp q B h w) := by
  have hi : h+r*d ∈ outer h d := arc_mem _ _ hr
  have hj : h+(-r)*d ∈ outer h d := arc_mem _ _ hu
  rw [echo,sample,sample,g.five_plus w _ hi,g.five_plus w _ hj]
  simp only [sub_self,zero_mul,capWave_zero,mul_one]
  ring

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
