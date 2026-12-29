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

/-- Frequency input 71: N=056, P=3478, R=29, H=1A. A denotes ten. -/
abbrev entry71 : Entry := ⟨{2,9},{1,10},0,0,2⟩

/-- Pair of column key sets obtained from entry 71 in panel 14. -/
abbrev site71 := entry71.toSheet 14

/-- Seven blocks of field coefficients for the moving test of sheet 71. -/
abbrev tapes71 : Tapes :=
  ![![0,9,9,0,0,4,1,7,0,3,0,0,0,0,5,5,3,4,6,7,10,0,10,10,8],
    ![0,0,0,1,5,0,0,0,0,0,6,3,3,6,0,0,0,0,0,0,0,0,0,0,0],
    ![2,6,10,0,0,7,2,7,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,8,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![6,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

theorem read71_0 : recorded site71 0 = tapes71 0 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read71_1 : recorded site71 1 = tapes71 1 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read71_2 : recorded site71 2 = tapes71 2 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read71_3 : recorded site71 3 = tapes71 3 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read71_4 : recorded site71 4 = tapes71 4 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read71_5 : recorded site71 5 = tapes71 5 := by
  funext i
  fin_cases i <;> decide +kernel

theorem read71_6 : recorded site71 6 = tapes71 6 := by
  funext i
  fin_cases i <;> decide +kernel

theorem join71 : recorded site71 = tapes71 := by
  funext k
  fin_cases k
  · exact read71_0
  · exact read71_1
  · exact read71_2
  · exact read71_3
  · exact read71_4
  · exact read71_5
  · exact read71_6

theorem first71 : stillQuote (tapes71 0) 1 ≤ entry71.one := by decide +kernel

theorem second71 : stillQuote (tapes71 0) 2 ≤ entry71.two := by decide +kernel

theorem shifted71 : diagonalQuote tapes71 ≤ entry71.shifted := by decide +kernel

theorem paid71 : Paid site71 entry71 :=
  free_price site71 entry71 tapes71 join71 (by decide)
    first71 second71 shifted71 (by decide)

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
