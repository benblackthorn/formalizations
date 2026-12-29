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

/-- Frequency input 62: N=1A, P=025, R=347, H=689. A denotes ten. -/
abbrev entry62 : Entry := ⟨{3,4,7},{6,8,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 62 in panel 13. -/
abbrev site62 := entry62.toSheet 13

/-- Twenty-five field coefficients for the stationary test of sheet 62. -/
abbrev zero62 : Block :=
  ![0,3,1,1,6,7,2,7,6,9,1,2,1,5,10,5,6,8,7,10,1,6,1,0,8]

theorem read62_0 : recorded site62 0 = zero62 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first62 : stillQuote zero62 1 ≤ entry62.one := by decide +kernel

theorem second62 : stillQuote zero62 2 ≤ entry62.two := by decide +kernel

theorem paid62 : Paid site62 entry62 :=
  regular_price site62 entry62 zero62 read62_0 (by decide) first62 second62

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
