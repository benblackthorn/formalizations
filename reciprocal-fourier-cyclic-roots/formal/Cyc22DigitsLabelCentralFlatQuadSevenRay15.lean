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

/-- Frequency input 15: N=128, P=456A, R=09, H=37. A denotes ten. -/
abbrev entry15 : Entry := ⟨{0,9},{3,7},0,0,0⟩

/-- Pair of column key sets obtained from entry 15 in panel 4. -/
abbrev site15 := entry15.toSheet 4

/-- Twenty-five field coefficients for the stationary test of sheet 15. -/
abbrev zero15 : Block :=
  ![0,2,8,7,8,2,4,6,2,3,5,3,5,10,7,2,10,5,4,5,8,3,1,2,8]

theorem read15_0 : recorded site15 0 = zero15 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first15 : stillQuote zero15 1 ≤ entry15.one := by decide +kernel

theorem second15 : stillQuote zero15 2 ≤ entry15.two := by decide +kernel

theorem paid15 : Paid site15 entry15 :=
  regular_price site15 entry15 zero15 read15_0 (by decide) first15 second15

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
