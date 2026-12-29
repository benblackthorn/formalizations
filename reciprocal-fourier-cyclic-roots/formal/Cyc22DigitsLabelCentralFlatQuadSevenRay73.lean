module

public import Cyc22DigitsLabelCentralFlatQuadSevenDiagonal

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

/-- Frequency input 73: N=056, P=3478, R=9A, H=12. A denotes ten. -/
abbrev entry73 : Entry := ⟨{9,10},{1,2},0,0,0⟩

/-- Pair of column key sets obtained from entry 73 in panel 14. -/
abbrev site73 := entry73.toSheet 14

/-- Seven blocks of field coefficients for the moving test of sheet 73. -/
abbrev tapes73 : Tapes :=
  ![![0,9,9,1,1,2,1,2,1,10,5,5,8,8,3,9,9,3,9,9,7,8,7,8,10],
    ![0,2,9,10,1,2,4,9,7,0,9,2,8,3,0,0,0,0,0,0,0,0,0,0,0],
    ![2,4,4,7,7,1,10,1,10,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,10,7,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![6,5,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

theorem read73_0 : recorded site73 0 = tapes73 0 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read73_1 : recorded site73 1 = tapes73 1 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read73_2 : recorded site73 2 = tapes73 2 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read73_3 : recorded site73 3 = tapes73 3 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read73_4 : recorded site73 4 = tapes73 4 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read73_5 : recorded site73 5 = tapes73 5 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read73_6 : recorded site73 6 = tapes73 6 := by
  funext i
  fin_cases i <;> decide +kernel

theorem join73 : recorded site73 = tapes73 := by
  funext k
  fin_cases k
  · exact read73_0
  · exact read73_1
  · exact read73_2
  · exact read73_3
  · exact read73_4
  · exact read73_5
  · exact read73_6

theorem first73 : stillQuote (tapes73 0) 1 ≤ entry73.one := by decide +kernel

theorem second73 : stillQuote (tapes73 0) 2 ≤ entry73.two := by decide +kernel

theorem shifted73 : diagonalQuote tapes73 ≤ entry73.shifted := by decide +kernel

theorem paid73 : Paid site73 entry73 :=
  free_price site73 entry73 tapes73 join73 (by decide)
    first73 second73 shifted73 (by decide)

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
