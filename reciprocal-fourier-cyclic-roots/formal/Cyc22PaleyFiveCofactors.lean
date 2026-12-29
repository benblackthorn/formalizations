module

public import Cyc22PaleyFivePatch

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem five_weight_one (x y u v : F) :
    x*fiveV y u v - y*fiveV x u v + u*fiveV x y v - v*fiveV x y u = 0 := by
  unfold fiveV
  ring

theorem five_weight_two (x y u v : F) :
    x^2*fiveV y u v - y^2*fiveV x u v + u^2*fiveV x y v - v^2*fiveV x y u = 0 := by
  unfold fiveV
  ring

variable {q : C22ProjectiveRoot} {l x y u v a b c : F}

theorem five_equal (ha : ReverseAxes a b c)
    (hz : fivePatch (capWave q) l x y u v a b c = 0) :
    fiveV x y v = fiveV x y u := by
  have h := five_moment hz 6
  simp only [fivePatch,five_at_six] at h
  have h₀ : fiveV a b c * 120 * (fiveV x y u - fiveV x y v) = 0 := by
    linear_combination h
  have hn := mul_ne_zero (five_v_ne ha) (show (120 : F) ≠ 0 by decide)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left hn)).symm

theorem five_centre (ha : ReverseAxes a b c) (hs : FiveSites x y u v)
    (hz : fivePatch (capWave q) l x y u v a b c = 0) : a+b+c = 4*l := by
  have h := five_moment hz 7
  have h₁ := five_weight_one x y u v
  simp only [fivePatch,five_at_seven,five_equal ha hz] at h h₁
  have h₀ : fiveV a b c * 210 * fiveV x y u * (v-u) * (4*l-(a+b+c)) = 0 := by
    linear_combination h - (420*l*fiveV a b c) * h₁
  have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (five_v_ne ha)
    (show (210 : F) ≠ 0 by decide)) (five_v_ne hs.first)) (sub_ne_zero.mpr hs.uv.symm)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left hn)).symm

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
