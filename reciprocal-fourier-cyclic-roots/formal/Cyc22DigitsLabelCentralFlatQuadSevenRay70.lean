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

/-- Frequency input 70: N=1A, P=025, R=389, H=467. A denotes ten. -/
abbrev entry70 : Entry := ⟨{3,8,9},{4,6,7},1,0,0⟩

/-- Pair of column key sets obtained from entry 70 in panel 13. -/
abbrev site70 := entry70.toSheet 13

/-- Twenty-five field coefficients for the stationary test of sheet 70. -/
abbrev zero70 : Block :=
  ![0,9,6,1,0,5,10,8,6,2,8,7,1,9,1,1,7,8,8,3,1,7,5,7,1]

theorem read70_0 : recorded site70 0 = zero70 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first70 : stillQuote zero70 1 ≤ entry70.one := by decide +kernel

theorem second70 : stillQuote zero70 2 ≤ entry70.two := by decide +kernel

theorem paid70 : Paid site70 entry70 :=
  regular_price site70 entry70 zero70 read70_0 (by decide) first70 second70

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
