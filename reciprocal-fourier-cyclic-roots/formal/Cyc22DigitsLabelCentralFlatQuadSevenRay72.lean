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

/-- Frequency input 72: N=056, P=3478, R=91, H=2A. A denotes ten. -/
abbrev entry72 : Entry := ⟨{9,1},{2,10},0,0,0⟩

/-- Pair of column key sets obtained from entry 72 in panel 14. -/
abbrev site72 := entry72.toSheet 14

/-- Seven blocks of field coefficients for the moving test of sheet 72. -/
abbrev tapes72 : Tapes :=
  ![![0,9,9,4,4,10,3,10,3,5,9,9,5,5,1,10,7,1,10,7,2,5,2,5,3],
    ![0,8,3,3,8,5,9,6,2,0,4,7,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![2,10,10,4,4,0,2,0,2,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,4,7,9,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![6,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

theorem read72_0 : recorded site72 0 = tapes72 0 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read72_1 : recorded site72 1 = tapes72 1 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read72_2 : recorded site72 2 = tapes72 2 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read72_3 : recorded site72 3 = tapes72 3 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read72_4 : recorded site72 4 = tapes72 4 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read72_5 : recorded site72 5 = tapes72 5 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read72_6 : recorded site72 6 = tapes72 6 := by
  funext i
  fin_cases i <;> decide +kernel

theorem join72 : recorded site72 = tapes72 := by
  funext k
  fin_cases k
  · exact read72_0
  · exact read72_1
  · exact read72_2
  · exact read72_3
  · exact read72_4
  · exact read72_5
  · exact read72_6

theorem first72 : stillQuote (tapes72 0) 1 ≤ entry72.one := by decide +kernel

theorem second72 : stillQuote (tapes72 0) 2 ≤ entry72.two := by decide +kernel

theorem shifted72 : diagonalQuote tapes72 ≤ entry72.shifted := by decide +kernel

theorem paid72 : Paid site72 entry72 :=
  free_price site72 entry72 tapes72 join72 (by decide)
    first72 second72 shifted72 (by decide)

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
