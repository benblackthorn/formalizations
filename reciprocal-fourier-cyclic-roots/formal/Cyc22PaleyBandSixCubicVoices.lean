module

public import Cyc22PaleyBandSixCubicPhase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Cubic

variable (q : C22ProjectiveRoot) (s k d : F) (u v : ℂ)

/-- The two coefficients at a signed diameter need not be equal. -/
@[expose] def tips := tip q s k d u + tip q s k (-d) v

/-- Union of shorter sets at a step and its triple. -/
@[expose] def shell (s d : F) := shorter s (3*d) ∪ shorter s d

theorem tips_value (r : F) :
    ft q (tips q s k d u v) (k+r) =
      capWave q (r*s) * (u*capWave q (r*d) + v*capWave q (r*(-d))) := by
  rw [tips,ft_add,Pi.add_apply,tip_wave,tip_wave,mul_add]

theorem tips_inside : Within (shorter s d) (tips q s k d u v) := by
  intro r hr
  by_contra h
  simp only [shorter,Finset.mem_insert,Finset.mem_singleton,sub_eq_add_neg,not_or] at h
  exact hr (by simp only [tips,tip,fourPulse,SevenOne.point,Pi.add_apply,
    ite_eq_right h.1,ite_eq_right h.2,zero_add])

/-- Combined tips at the triple step and at the original step. -/
@[expose] def main :=
  tips q s k (3*d) 2 (-2) + tips q s k d u v

theorem main_inside : Within (shell s d) (main q s k d u v) := by
  intro r hr
  by_cases h : tips q s k (3*d) 2 (-2) r = 0
  · refine Finset.mem_union.mpr (.inr (tips_inside q s k d u v r ?_))
    intro he
    exact hr (by rw [main,Pi.add_apply,h,he,zero_add])
  · exact Finset.mem_union.mpr (.inl (tips_inside q s k (3*d) 2 (-2) r h))

theorem main_live (hd : d ≠ 0) : main q s k d u v ≠ 0 := by
  have hi := affine_inj s hd
  have he : s+3*d ≠ s+ -(3*d) := by
    rw [← neg_mul]
    exact fun hh => (show (3:F) ≠ -3 by decide) (hi hh)
  have hp : s+3*d ≠ s+d := by
    have hs := fun hh : s+3*d = s+1*d => (show (3:F) ≠ 1 by decide) (hi hh)
    simpa only [one_mul] using hs
  have hn : s+3*d ≠ s+ -d := by
    have hs := fun hh : s+3*d = s+(-1)*d => (show (3:F) ≠ -1 by decide) (hi hh)
    simpa only [neg_one_mul] using hs
  intro h
  have ht := congrFun h (s+3*d)
  simp only [main,tips,tip,fourPulse,SevenOne.point,Pi.add_apply,Pi.zero_apply,
    ite_true,ite_eq_right he,ite_eq_right hp,ite_eq_right hn,add_zero] at ht
  exact mul_ne_zero two_ne_zero (capWave_ne q _) ht

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
