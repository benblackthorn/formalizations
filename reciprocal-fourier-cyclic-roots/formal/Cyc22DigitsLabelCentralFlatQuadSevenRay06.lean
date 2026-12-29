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

/-- Frequency input 06: N=01A, P=3789, R=26, H=45. A denotes ten. -/
abbrev entry06 : Entry := ⟨{2,6},{4,5},0,1,0⟩

/-- Pair of column key sets obtained from entry 06 in panel 1. -/
abbrev site06 := entry06.toSheet 1

/-- Twenty-five field coefficients for the stationary test of sheet 06. -/
abbrev zero06 : Block :=
  ![0,4,3,8,4,7,6,4,7,1,1,0,0,8,6,2,6,7,9,7,10,5,7,1,3]

theorem read06_0 : recorded site06 0 = zero06 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first06 : stillQuote zero06 1 ≤ entry06.one := by decide +kernel

theorem second06 : stillQuote zero06 2 ≤ entry06.two := by decide +kernel

theorem paid06 : Paid site06 entry06 :=
  regular_price site06 entry06 zero06 read06_0 (by decide) first06 second06

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
