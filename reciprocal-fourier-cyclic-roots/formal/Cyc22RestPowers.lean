module

public import Cyc22RestRay

/-! Only the odd part of the sixth moment is needed. -/

public section

open Cyc22.Eleven.Fixture.Transport.Cover.Moment renaming e2 → quad

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Evaluation of the specified monomial at a residue. -/
@[expose] def powAt (n : ℕ) (x : F) : F := x^n

private theorem last_of_sum {x y z : F} (h : x+y+z = 0) : z = -(x+y) := by
  calc
    z = x+y+z - (x+y) := by ring
    _ = -(x+y) := by rw [h, zero_sub]

private theorem third {x y z : F} (h : x+y+z = 0) (u : F) :
    triple (powAt 3) u x y z =
      3*u^3 - 6*u*quad x y z + 3*(x*y*z) := by
  rw [last_of_sum h]
  unfold triple powAt quad
  ring

private theorem fourth {x y z : F} (h : x+y+z = 0) (u : F) :
    triple (powAt 4) u x y z =
      3*u^4 - 12*u^2*quad x y z + 12*u*(x*y*z) + 2*(quad x y z)^2 := by
  rw [last_of_sum h]
  unfold triple powAt quad
  ring

private theorem fifth {x y z : F} (h : x+y+z = 0) (u : F) :
    triple (powAt 5) u x y z =
      3*u^5 - 20*u^3*quad x y z + 10*u*(quad x y z)^2 +
        (30*u^2 - 5*quad x y z)*(x*y*z) := by
  rw [last_of_sum h]
  unfold triple powAt quad
  ring

private theorem sixth {x y z : F} (h : x+y+z = 0) (u : F) :
    triple (powAt 6) u x y z - triple (powAt 6) (-u) x y z =
      (120*u^3 - 60*u*quad x y z)*(x*y*z) := by
  rw [last_of_sum h]
  unfold triple powAt quad
  ring

variable {i j k : F} (h : i+j+k = 0) (a t v : F)
include h

theorem gap_three : gap (powAt 3) a i j k t v = 3 * (link a i j k * holes a v) := by
  unfold gap turn
  rw [third (ray_sum h a v), third (ray_sum h (-a) v), ray_quad h, ray_quad h, neg_sq]
  rw [← prod_gap a i j k v]
  unfold prodRay
  ring

theorem gap_four :
    gap (powAt 4) a i j k t v = 12 * (t*v) * (link a i j k * holes a v) := by
  unfold gap turn
  rw [fourth (ray_sum h a v), fourth (ray_sum h (-a) v), ray_quad h, ray_quad h, neg_sq]
  rw [← prod_gap a i j k v]
  unfold prodRay
  ring

theorem gap_five :
    gap (powAt 5) a i j k t v =
      (30*(t*v)^2 - 5*quad i j k*(v^2+3*a^2)) * (link a i j k * holes a v) := by
  unfold gap turn
  rw [fifth (ray_sum h a v), fifth (ray_sum h (-a) v), ray_quad h, ray_quad h, neg_sq]
  rw [← prod_gap a i j k v]
  unfold prodRay
  ring

theorem gap_six :
    gap (powAt 6) a i j k t v - gap (powAt 6) a i j k (-t) v =
      (120*(t*v)^3 - 60*(t*v)*quad i j k*(v^2+3*a^2)) *
        (link a i j k * holes a v) := by
  unfold gap turn
  rw [neg_mul, sub_sub_sub_comm]
  rw [sixth (ray_sum h a v), sixth (ray_sum h (-a) v), ray_quad h, ray_quad h, neg_sq]
  rw [← prod_gap a i j k v]
  unfold prodRay
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
