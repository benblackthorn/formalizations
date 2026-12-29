module

public import Cyc22PaleyFiveCofactors

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {l x y u v a b c : F}

theorem five_cubic (ha : ReverseAxes a b c) (hs : FiveSites x y u v)
    (hz : fivePatch (capWave q) l x y u v a b c = 0) :
    v*(v-x)*(v-y) = u*(u-x)*(u-y) := by
  have h := five_equal ha hz
  have hn := mul_ne_zero (mul_ne_zero hs.first.nz₁ hs.first.nz₂)
    (sub_ne_zero.mpr hs.first.ab.symm)
  apply mul_left_cancel₀ hn
  unfold fiveV at h
  linear_combination h

/-- The two ordinary cofactor sums are subtracted only after the
translated seventh and eighth orders have been expanded. -/
theorem five_alternative (ha : ReverseAxes a b c) (hs : FiveSites x y u v)
    (hz : fivePatch (capWave q) l x y u v a b c = 0) :
    threeE a b c = 6*l^2 ∨ 3*(u+v) = 2*(x+y) := by
  have h := five_moment hz 8
  have h₁ := five_weight_one x y u v
  have h₂ := five_weight_two x y u v
  have hm := five_centre ha hs hz
  have ht : fiveH a b c = (4*l)^2-threeE a b c := by rw [fiveH,hm]
  simp only [fivePatch,five_at_eight,five_equal ha hz,ht,hm] at h h₁ h₂
  have expand (z : F) : fiveH x y z = (x+y+z)^2 - (x*y+x*z+y*z) := rfl
  have expandE (z : F) : threeE x y z = x*y+x*z+y*z := rfl
  simp only [expand,expandE] at h
  have h₀ : fiveV a b c * 112 * fiveV x y u * (v-u) *
      ((threeE a b c-6*l^2) * (3*(u+v)-2*(x+y))) = 0 := by
    linear_combination h - (3360*l^2*(x+y+u+v)*fiveV a b c) * h₁
      + (1680*l^2*fiveV a b c) * h₂
  have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (five_v_ne ha)
    (show (112 : F) ≠ 0 by decide)) (five_v_ne hs.first)) (sub_ne_zero.mpr hs.uv.symm)
  simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp h₀).resolve_left hn

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
