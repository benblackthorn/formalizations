module

public import Cyc22ReverseMirrorTests

/-! Two differences of minority columns force two independent cubic coefficients. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

private theorem two_sums {a b c u v : F}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hq : (b^2-a^2)*u + (c^2-a^2)*v = 0)
    (hl : (b-a)*u + (c-a)*v = 0) : u = 0 ∧ v = 0 := by
  have h : (b-c)*(b-a)*u = 0 := by
    linear_combination hq - (c+a)*hl
  have hu := (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hab.symm))
  rw [hu,mul_zero,zero_add] at hl
  exact ⟨hu,(mul_eq_zero.mp hl).resolve_left (sub_ne_zero.mpr hac.symm)⟩

theorem fourth_differences {E : Keys} (he : E.card = 4)
    {a b c : F} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (r s u v : F)
    (h : ∀ e ∈ E, r + s*e + ((b-e)^4-(a-e)^4)*u + ((c-e)^4-(a-e)^4)*v = 0) :
    r = 0 ∧ s = 0 ∧ u = 0 ∧ v = 0 := by
  have j := test_four he (r+(b^4-a^4)*u+(c^4-a^4)*v)
    (s-4*((b^3-a^3)*u+(c^3-a^3)*v)) (6*((b^2-a^2)*u+(c^2-a^2)*v))
    (-4*((b-a)*u+(c-a)*v)) (by
      intro e he'
      rw [← h e he']
      ring)
  have hq := (mul_eq_zero.mp j.2.2.1).resolve_left (show (6 : F) ≠ 0 by decide)
  have hl := (mul_eq_zero.mp j.2.2.2).resolve_left (show (-4 : F) ≠ 0 by decide)
  obtain ⟨hu,hv⟩ := two_sums hab hac hbc hq hl
  exact ⟨by simpa [hu,hv] using j.1, by simpa [hu,hv] using j.2.1, hu,hv⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
