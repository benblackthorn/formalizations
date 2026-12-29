module

public import Cyc22PaleyFourExpansion

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem four_no_square : ∀ u v : F, u ≠ 0 → u^2+v^2 ≠ 0 := by decide

/-- Use the first three informative orders of exactly one physical
cofactor relation. When l is one of the three tone offsets, it is
the minority coordinate and the midpoint of the majority triple. -/
theorem four_force {q : C22ProjectiveRoot} {l x u v a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hs : ReverseAxes x u v)
    (hz : fourPatch (capWave q) l x u v a b = 0) :
    x = u+v ∧ a+b = 3*l ∧ (l=0 ∨ a=l ∨ b=l) := by
  have hr := four_v_ne ha hb hab
  have ht := four_v_ne hs.nz₂ hs.nz₃ hs.bc
  have hx : x = u+v := by
    have h := four_moment hz 3
    rw [four_patch_three] at h
    have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (show (6 : F) ≠ 0 by decide)
      hr) hs.nz₁) (sub_ne_zero.mpr hs.bc.symm)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)).symm
  have hm : a+b = 3*l := by
    have h := four_moment hz 4
    rw [four_patch_four hx] at h
    have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (show (8 : F) ≠ 0 by decide)
      hr) hs.nz₁) ht
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)).symm
  have h := four_moment hz 6
  rw [four_patch_six hx hm] at h
  have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (show (-24 : F) ≠ 0 by decide) hr) hs.nz₁) ht) (four_no_square u v hs.nz₂)
  refine ⟨hx,hm,?_⟩
  simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp h).resolve_left hn

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
