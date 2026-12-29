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

/-- Frequency input 35: N=1A, P=268, R=045, H=379. A denotes ten. -/
abbrev entry35 : Entry := ⟨{0,4,5},{3,7,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 35 in panel 10. -/
abbrev site35 := entry35.toSheet 10

/-- Twenty-five field coefficients for the stationary test of sheet 35. -/
abbrev zero35 : Block :=
  ![0,4,6,0,5,8,10,5,7,3,4,5,10,2,1,0,10,8,0,2,5,8,4,4,7]

theorem read35_0 : recorded site35 0 = zero35 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first35 : stillQuote zero35 1 ≤ entry35.one := by decide +kernel

theorem second35 : stillQuote zero35 2 ≤ entry35.two := by decide +kernel

theorem paid35 : Paid site35 entry35 :=
  regular_price site35 entry35 zero35 read35_0 (by decide) first35 second35

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
