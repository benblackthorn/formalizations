module

import Cyc22SixColumnHigh
public import Cyc22ReverseQuarticUnits

/-! Clear order denominators without dividing by the unknown linear coefficient. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming mod11 → eleven

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem sixfold (a t : F) :
    (t^3 / 6 + a*t)*6 = t^3 + 6*a*t := by
  rw [add_mul, div_mul_cancel₀ _ ne6]
  ring

theorem clear_fourth (M N A B w t : F) :
    (M*t^4/24 + (A*M + B*N)*t^2/2 + w*t)*24 =
      M*t^4 + 12*(A*M + B*N)*t^2 + 24*w*t := by
  have e := div_mul_cancel₀ (M*t^4) ne24
  have f := div_mul_cancel₀ ((A*M + B*N)*t^2) ne2
  linear_combination e + 12*f

theorem coefficient_zero {p u τ : F} (hp : p ≠ 0)
    (h : 6*(-p/20)*τ + 12*(p*u/30) = 0) : u + 2*τ = 0 := by
  have e := div_mul_cancel₀ (-p) ne20
  have f := div_mul_cancel₀ (p*u) ne30
  have he : p * (4*u - 3*τ) = 0 := by
    linear_combination 10*h - (3*τ)*e - 4*f
  have hu := (mul_eq_zero.mp he).resolve_left hp
  have hz : 4*(u+2*τ) = 0 := by
    linear_combination hu + τ*eleven
  exact (mul_eq_zero.mp hz).resolve_left ne4

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
