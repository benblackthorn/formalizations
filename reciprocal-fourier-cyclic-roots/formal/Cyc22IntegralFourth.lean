module

public import Cyc22IntegralClean

/-! Fourth order uses both degree-nine reduction and the second-order correction at degree four. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter.Upper

variable {p : Masks} {Q : Quad} {f g : Digits} {c : F} {j : Jet}

/-- Fourth-order relations between jet parameters and the digit coefficients. -/
structure FourthOrder (j : Jet) (f g : Digits) : Prop where
  six : 840 * f 4 6 = -120 * j.u * f 2 6 - 6 * j.w
  eight : 3024 * f 4 8 = j.u ^ 2 - j.w
  minor : 360 * (g 4 5 / g 0 1) = j.E ^ 2
  difference : f 4 6 - f 4 8 = 5 * (g 4 5 / g 0 1)

theorem Dossier.fourth (h : Dossier p Q j c f g) : FourthOrder j f g := by
  have a := h.clean
  constructor
  · have e := f46 h.large
    rw [a.secondFour, a.vanishThird, a.middle] at e
    apply mul_left_cancel₀ (show (6 : F) ≠ 0 by decide)
    linear_combination e
  · have e := f48 h.large
    rw [a.vanishFifth, a.monic] at e
    apply mul_left_cancel₀ (show (120 : F) ≠ 0 by decide)
    linear_combination e - 120 * j.u * h.second.sixTop
  · have e := g45 h.small
    rw [a.vanishSecond] at e
    apply mul_right_cancel₀ h.slope_live
    rw [mul_assoc, div_mul_cancel₀ _ h.slope_live]
    apply mul_left_cancel₀ (show (2 : F) ≠ 0 by decide)
    linear_combination e - j.E * g23 h.small
  · have hz : g 4 3 = 0 := by
      have e := g43 h.small
      rw [a.fixedLinear, a.vanishZero] at e
      apply mul_left_cancel₀ (show (24 : F) ≠ 0 by decide)
      linear_combination e
    have he := h.late.fourth
    rw [hz, add_zero] at he
    apply mul_right_cancel₀ h.slope_live
    rw [mul_assoc (5 : F), div_mul_cancel₀ _ h.slope_live]
    exact he

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
