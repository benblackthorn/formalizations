module

public import Cyc22PaleySevenFiveHoles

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

variable {q : C22ProjectiveRoot} {g h : F} {R : Keys} {L : Line q g R}

theorem Shared.zero_west (s : Shared L 0) (hr : R.card = 5) :
    west (board q g R) (chi q g) 0 = 0 := by
  simpa only [s.off,mul_zero,add_zero] using s.first_row hr

theorem Shared.zero_common (s : Shared L h) (hr : R.card = 5) :
    commonBlock (board q g R) (chi q g) h = 0 := by
  unfold commonBlock
  linear_combination (board q g R).n3 * s.first_row hr + (board q g R).n2 * s.second_row hr

theorem Shared.zero_four (s : Shared L 4) (hr : R.card = 5) :
    closeFour (board q g R) (chi q g) = 0 := by
  have ht := s.third_row hr
  rw [s.off,mul_zero,add_zero] at ht
  unfold closeFour
  linear_combination (board q g R).n3 * ht + (board q g R).n4 * s.second_row hr

theorem Shared.zero_five (s : Shared L 5) (hr : R.card = 5) :
    closeFive (board q g R) (chi q g) = 0 := by
  unfold closeFive
  linear_combination (board q g R).n3 * (board q g R).n1 * s.third_row hr +
    (board q g R).n3 * (board q g R).n0 * s.last_row hr +
    ((board q g R).n1 * (board q g R).n4 - (board q g R).n0 * (board q g R).n5) *
      s.second_row hr

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
