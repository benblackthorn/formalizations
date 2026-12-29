module

public import Cyc22RestCofactors

/-! Zeroth through third weighted moments, retaining both frequency signs. -/

public section

open Cyc22.Eleven.Fixture.Transport.Cover.Moment renaming e2 → quad

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Power sum at three sites weighted by the quadratic hole factors. -/
@[expose] def mu (a x y z : F) (n : ℕ) : F :=
  holes a x*x^n + holes a y*y^n + holes a z*z^n

variable {i j k : F} (h : i+j+k = 0) (a x y z t : F)
include h

theorem third_sum :
    combine (powAt 3) a i j k x y z t =
      3 * link a i j k * mu a x y z 0 := by
  unfold combine mu
  simp only [gap_three h]
  ring

theorem fourth_sum :
    combine (powAt 4) a i j k x y z t =
      12 * link a i j k * mu a x y z 1 * t := by
  unfold combine mu
  simp only [gap_four h]
  ring

theorem fifth_sum :
    combine (powAt 5) a i j k x y z t =
      5 * link a i j k * ((6*t^2 - quad i j k)*mu a x y z 2 -
        3*a^2*quad i j k*mu a x y z 0) := by
  unfold combine mu
  simp only [gap_five h]
  ring

theorem sixth_sum :
    combine (powAt 6) a i j k x y z t - combine (powAt 6) a i j k x y z (-t) =
      60 * link a i j k * t * ((2*t^2 - quad i j k)*mu a x y z 3 -
        3*a^2*quad i j k*mu a x y z 1) := by
  let G := gap (powAt 6) a i j k
  calc
    _ = (G t x - G (-t) x) + (G t y - G (-t) y) +
        (G t z - G (-t) z) := by unfold combine G; ring
    _ = _ := by
      unfold G mu
      rw [gap_six h, gap_six h, gap_six h]
      ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
