module

public import Cyc22PaleySevenFiveSharedLine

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

theorem Shared.first_row (s : Shared L h) (hr : R.card = 5) :
    west (board q g R) (chi q g) h + (board q g R).n2 * signalAt L h 0 = 0 := by
  have r := shifted_run hr L h (-3)
  rw [show (-3:F)+1 = -2 by decide, show (-3:F)+2 = -1 by decide,
    show (-3:F)+3 = 0 by decide, show (-3:F)+4 = 1 by decide, show (-3:F)+5 = 2 by decide,
    s.plus s.west3,s.minus s.west2,s.minus s.west1,s.plus s.east1,s.plus s.east2] at r
  dsimp only [west,recur5] at r ⊢
  linear_combination r

theorem Shared.second_row (s : Shared L h) (hr : R.card = 5) :
    innerBlock (board q g R) (chi q g) h - (board q g R).n3 * signalAt L h 0 = 0 := by
  have r := shifted_run hr L h (-2)
  rw [show (-2:F)+1 = -1 by decide, show (-2:F)+2 = 0 by decide,
    show (-2:F)+3 = 1 by decide, show (-2:F)+4 = 2 by decide, show (-2:F)+5 = 3 by decide,
    s.minus s.west2,s.minus s.west1,s.plus s.east1,s.plus s.east2,s.minus s.east3] at r
  dsimp only [innerBlock,recur5] at r ⊢
  linear_combination r

theorem Shared.third_row (s : Shared L h) (hr : R.card = 5) :
    outerBlock (board q g R) (chi q g) h + (board q g R).n4 * signalAt L h 0 +
      (board q g R).n0 * signalAt L h 4 = 0 := by
  have r := shifted_run hr L h (-1)
  rw [show (-1:F)+1 = 0 by decide, show (-1:F)+2 = 1 by decide,
    show (-1:F)+3 = 2 by decide, show (-1:F)+4 = 3 by decide, show (-1:F)+5 = 4 by decide,
    s.minus s.west1,s.plus s.east1,s.plus s.east2,s.minus s.east3] at r
  dsimp only [outerBlock,recur5] at r ⊢
  linear_combination r

theorem Shared.last_row (s : Shared L 5) (hr : R.card = 5) :
    east (board q g R) (chi q g) 5 - (board q g R).n5 * signalAt L 5 0 -
      (board q g R).n1 * signalAt L 5 4 = 0 := by
  have r := shifted_run hr L 5 0
  simp only [zero_add,s.plus s.east1,s.plus s.east2,s.minus s.east3,s.off] at r
  dsimp only [east,recur5] at r ⊢
  linear_combination r

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
