module

public import Cyc22PaleySevenFiveWindows

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

theorem no_direction {a b c d u v : ℂ} (live : u ≠ 0 ∨ v ≠ 0)
    (e : u*a + v*b = 0) (f : u*c + v*d = 0) : a*d - b*c = 0 := by
  rcases live with h | h
  · apply (mul_eq_zero.mp (show u*(a*d - b*c) = 0 by
      linear_combination d * e - b * f)).resolve_left h
  exact (mul_eq_zero.mp (show v*(a*d - b*c) = 0 by
    linear_combination a * f - c * e)).resolve_left h

variable {q : C22ProjectiveRoot} {g : F} {R : Keys} {L : Line q g R}

theorem Fixed.free_zero (s : Fixed L) (hr : R.card = 5) :
    freeTest (board q g R) (chi q g) = 0 := by
  apply no_direction L.live
  · have r := run_at hr L 2
    rw [show (2:F)+1=3 by decide, show (2:F)+2=4 by decide,
      show (2:F)+3=5 by decide, show (2:F)+4=6 by decide, show (2:F)+5=7 by decide,
      eq_neg_of_add_eq_zero_left s.pos2, sub_eq_zero.mp s.neg3, sub_eq_zero.mp s.neg4,
      eq_neg_of_add_eq_zero_left s.pos5, sub_eq_zero.mp s.neg6,
      eq_neg_of_add_eq_zero_left s.pos7] at r
    dsimp only [firstBlock,opposite,Line.low,pair,recur5] at r ⊢
    linear_combination -r
  have r := run_at hr L 3
  rw [show (3:F)+1=4 by decide, show (3:F)+2=5 by decide,
    show (3:F)+3=6 by decide, show (3:F)+4=7 by decide, show (3:F)+5=8 by decide,
    sub_eq_zero.mp s.neg3, sub_eq_zero.mp s.neg4, eq_neg_of_add_eq_zero_left s.pos5,
    sub_eq_zero.mp s.neg6, eq_neg_of_add_eq_zero_left s.pos7,
    eq_neg_of_add_eq_zero_left s.pos8] at r
  dsimp only [secondBlock,opposite,Line.low,pair,recur5] at r ⊢
  linear_combination -r

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
