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

/-- Frequency input 63: N=1A, P=025, R=348, H=679. A denotes ten. -/
abbrev entry63 : Entry := ⟨{3,4,8},{6,7,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 63 in panel 13. -/
abbrev site63 := entry63.toSheet 13

/-- Twenty-five field coefficients for the stationary test of sheet 63. -/
abbrev zero63 : Block :=
  ![0,4,0,3,9,5,8,1,9,7,10,4,7,9,0,3,10,5,6,10,8,5,10,2,8]

theorem read63_0 : recorded site63 0 = zero63 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first63 : stillQuote zero63 1 ≤ entry63.one := by decide +kernel

theorem second63 : stillQuote zero63 2 ≤ entry63.two := by decide +kernel

theorem paid63 : Paid site63 entry63 :=
  regular_price site63 entry63 zero63 read63_0 (by decide) first63 second63

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
