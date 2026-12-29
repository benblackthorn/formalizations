module

public import Cyc22PaleyEightNoSpareRepeatCentered

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

/-- Cubic expression in the displacement with quadratic and cubic moment corrections. -/
abbrev top (s q u : F) := 2*s^3+2*s+63*s*q+18*u
/-- Mixed sum of the scaled second and third moments. -/
abbrev nextAt (s q u : F) := -42*s*q-18*u

theorem gap_four (t : Quartet) (m : CentralFold.TripleJets.Labels) (x : F) :
    24*gap t m 4 x =
      (4*top (phase t) (square t) (cube t))*(x^4*weight m x) +
      (4*nextAt (phase t) (square t) (cube t)*center3 m)*(x^3*weight m x) +
      (84*phase t*square t*offset m + 24*cube t*c₁ m)*(x^2*weight m x) +
      (24*cube t*c₀ m)*(x^1*weight m x) := by
  rw [before_center]
  unfold top nextAt
  linear_combination
    (84*phase t*square t*x^2*weight m x)*border_form m x +
    (24*cube t*x*weight m x)*border_cube m x

variable {E : Keys} {m : CentralFold.TripleJets.Labels} {t : Quartet}

theorem EqualPrices.fourth_law (f : EqualPrices E m t)
    (e : powerAt E m 2 = 0) (n : powerAt E m 3 ≠ 0)
    {M : F} (r : powerAt E m 4 = M*powerAt E m 3) :
    top (phase t) (square t) (cube t)*M +
      nextAt (phase t) (square t) (cube t)*center3 m = 0 := by
  have u := f.weighted (by decide : 4 ≤ 4) 24 _ _ _ _ (gap_four t m)
  simp only [e,f.first,r,mul_zero,add_zero] at u
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (4:F) ≠ 0) n)
  linear_combination u

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
