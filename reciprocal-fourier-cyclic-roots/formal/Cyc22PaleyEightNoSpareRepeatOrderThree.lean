module

public import Cyc22PaleyEightNoSpareRepeatSums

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

/-- Quadratic expression in the displacement and the second moment. -/
abbrev third (s q : F) := 2+6*s^2+63*q

theorem gap_three (t : Quartet) (m : CentralFold.TripleJets.Labels) (x : F) :
    12*gap t m 3 x =
      0*(x^4*weight m x) + (2*third (phase t) (square t))*(x^3*weight m x) +
      (-84*center3 m*square t)*(x^2*weight m x) +
      (42*square t*offset m)*(x^1*weight m x) := by
  have p := scale_three t m (argument t 1) x
  have q := scale_three t m (argument t (-1)) x
  unfold gap phase square third
  unfold argument at p q ⊢
  unfold curvature at p q
  linear_combination p - q

variable {E : Keys} {m : CentralFold.TripleJets.Labels} {t : Quartet}

theorem EqualPrices.third_law (f : EqualPrices E m t)
    (e : powerAt E m 2 = 0) (n : powerAt E m 3 ≠ 0) :
    third (phase t) (square t) = 0 := by
  have u := f.weighted (by decide : 3 ≤ 4) 12 0 _ _ _ (gap_three t m)
  simp only [zero_mul,zero_add,e,f.first,mul_zero,add_zero] at u
  exact (mul_eq_zero.mp ((mul_eq_zero.mp u).resolve_right n)).resolve_left
    (by decide : (2:F) ≠ 0)

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
