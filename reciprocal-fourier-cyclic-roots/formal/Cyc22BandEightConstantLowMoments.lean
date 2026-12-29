module

public import Cyc22BandEightConstantColumnsImage

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open AdjFold.Twelve (opp)

noncomputable section

namespace BandEight.ConstantRows

section Field
variable {F : Type*} [Field F]

/-- The derivative denominator is exactly P_N'(x) at each of the three
distinct centered minority keys. No unsigned or arbitrary pair weights. -/
@[expose] def moment (x y z v : F) (j : ℕ) : F :=
  v*x^j/((x-y)*(x-z)) + v*y^j/((y-x)*(y-z)) + v*z^j/((z-x)*(z-y))

theorem low_moments (x y z v : F) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    moment x y z v 0 = 0 ∧ moment x y z v 1 = 0 ∧
      moment x y z v 2 = v ∧ moment x y z v 3 = (x+y+z)*v ∧
      moment x y z v 4 = ((x+y+z)^2-(x*y+x*z+y*z))*v := by
  have a : x-y ≠ 0 := sub_ne_zero.mpr hxy
  have b : x-z ≠ 0 := sub_ne_zero.mpr hxz
  have c : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have d : y-z ≠ 0 := sub_ne_zero.mpr hyz
  have e : z-x ≠ 0 := sub_ne_zero.mpr hxz.symm
  have f : z-y ≠ 0 := sub_ne_zero.mpr hyz.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    unfold moment <;> field_simp [a, b, c, d, e, f] <;> ring

/-- If d,e are the two other roots of the centered opposite coset, its
degree-four and degree-three coefficients are zero. The omitted-factor scale
is therefore (d*e)*v, not a factor carrying an unexplained sign. -/
theorem scale_from_other_two (x y z d e v : F)
    (h1 : x+y+z+d+e = 0)
    (h2 : x*y+x*z+y*z+(x+y+z)*(d+e)+d*e = 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hv : v ≠ 0) :
    (((x+y+z)^2-(x*y+x*z+y*z))*v) ≠ 0 := by
  have product : d*e = (x+y+z)^2-(x*y+x*z+y*z) := by
    linear_combination h2 - (x+y+z)*h1
  rw [← product]
  exact mul_ne_zero (mul_ne_zero hd he) hv

end Field
end BandEight.ConstantRows
end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
