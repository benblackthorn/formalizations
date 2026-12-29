module

public import Cyc22CenteredPhysical

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

namespace ThreeCut

open SevenOne.Balanced

/-- All ordered possible ratio-three pairs in a centered triple. -/
abbrev sixPairs (x y z : F) :=
  (y-3*x)*(x-3*y)*(z-3*x)*(x-3*z)*(z-3*y)*(y-3*z)

set_option maxHeartbeats 600000 in
/-- The four discarded directions are excluded by nonzero, distinct
labels. The ten factors reduce to a difference of tenth powers. -/
theorem ten_directions (x y : F) :
    sixPairs x y (-x-y) * ((y-x)*(y+x)*(y+2*x)*(2*y+x)) =
      288*(x^10-y^10) := by
  unfold sixPairs
  linear_combination
    (144*x^9*y-46*x^8*y^2-1287*x^7*y^3-2004*x^6*y^4+
      2004*x^4*y^6+1287*x^3*y^7+46*x^2*y^8-144*x*y^9) *
      (by decide : (11:F) = 0)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → tenth

theorem some_three {x y z : F} (a : x ≠ 0) (b : y ≠ 0) (c : z ≠ 0)
    (d : x ≠ y) (e : x ≠ z) (f : y ≠ z) (h : x+y+z = 0) :
    y = 3*x ∨ x = 3*y ∨ z = 3*x ∨ x = 3*z ∨ z = 3*y ∨ y = 3*z := by
  have v := ten_directions x y
  rw [show -x-y = z by linear_combination -h,tenth a,tenth b,sub_self,mul_zero] at v
  have yx : y+x ≠ 0 := fun u => c (by linear_combination h - u)
  have ya : y+2*x ≠ 0 := fun u => e (by linear_combination u - h)
  have xb : 2*y+x ≠ 0 := fun u => f (by linear_combination u - h)
  have s := (mul_eq_zero.mp v).resolve_right
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr d.symm) yx) ya) xb)
  simpa only [sixPairs,mul_eq_zero,sub_eq_zero,or_assoc] using s

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
