module

public import Cyc22IntegralClean

/-! The degree-eight reduction equates the fifth-minus-seventh term to the cubic minority term. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter.Upper

variable {p : Masks} {Q : Quad} {f g : Digits} {c : F} {j : Jet}

/-- Third-order constraints on the two digit arrays and the jet data. -/
structure ThirdOrder (j : Jet) (f g : Digits) : Prop where
  five : 20 * f 3 5 = j.v
  seven : 336 * f 3 7 = j.v
  minor : 60 * (g 3 4 / g 0 1) = j.J
  difference : f 3 5 - f 3 7 = 5 * (g 3 4 / g 0 1)

theorem Dossier.third (h : Dossier p Q j c f g) : ThirdOrder j f g := by
  have a := h.clean
  constructor
  · have e := f35 h.large
    rw [a.vanishThird, a.middle] at e
    apply mul_left_cancel₀ (show (36 : F) ≠ 0 by decide)
    linear_combination e
  · have e := f37 h.large
    rw [a.vanishFifth, a.monic] at e
    apply mul_left_cancel₀ (show (120 : F) ≠ 0 by decide)
    linear_combination e
  · have e := g34 h.small
    rw [a.vanishSecond] at e
    apply mul_right_cancel₀ h.slope_live
    rw [mul_assoc, div_mul_cancel₀ _ h.slope_live]
    apply mul_left_cancel₀ (show (2 : F) ≠ 0 by decide)
    linear_combination e
  · have hz : g 3 2 = 0 := by
      have e := g32 h.small
      rw [a.vanishZero] at e
      apply mul_left_cancel₀ (show (6 : F) ≠ 0 by decide)
      linear_combination e
    have he := h.late.third
    rw [hz, add_zero] at he
    apply mul_right_cancel₀ h.slope_live
    rw [mul_assoc (5 : F), div_mul_cancel₀ _ h.slope_live]
    exact he

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
