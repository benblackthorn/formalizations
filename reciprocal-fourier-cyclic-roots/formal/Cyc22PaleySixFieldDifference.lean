module

public import Cyc22PaleySixFieldShell

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- A difference equation on each pair of equal-sign rows. No
denominator is introduced, and neither symmetrized amplitude is assumed. -/
theorem incompatible (q : C22ProjectiveRoot) {a b : F} (hs : Separate a b)
    (z u v c : ℂ) (hc : c ≠ 0)
    (h₀ : z + u*2 + v*2 = 2*c)
    (h₁ : z + u*J q a + v*J q b = 2*c)
    (h₃ : z + u*J q (3*a) + v*J q (3*b) = -(2*c))
    (h₅ : z + u*J q (5*a) + v*J q (5*b) = -(2*c)) : False := by
  have hp : u*(J q a-2)+v*(J q b-2) = 0 := by linear_combination h₁-h₀
  have hm : u*((J q a-2)*shapeH q a) + v*((J q b-2)*shapeH q b) = 0 := by
    rw [← cosine_factor,← cosine_factor]
    linear_combination h₅-h₃
  have hu : u = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (shapeH_ne q hs))
    apply mul_right_cancel₀ (j_nonzero q hs.1)
    linear_combination hm - shapeH q b * hp
  have hv : v = 0 := by
    rw [hu,zero_mul,zero_add] at hp
    exact (mul_eq_zero.mp hp).resolve_right (j_nonzero q hs.2.1)
  rw [hu,hv] at h₀ h₃
  apply hc
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  linear_combination h₃-h₀

theorem scale_separate {d a b : F} (hd : d ≠ 0) (hs : Separate a b) :
    Separate (d*a) (d*b) :=
  ⟨mul_ne_zero hd hs.1,mul_ne_zero hd hs.2.1,fun h => hs.2.2.1 (mul_left_cancel₀ hd h),
    fun h => hs.2.2.2 (mul_left_cancel₀ hd (h.trans (mul_neg d b).symm))⟩

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
