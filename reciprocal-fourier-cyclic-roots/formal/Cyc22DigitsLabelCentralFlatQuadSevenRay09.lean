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

/-- Frequency input 09: N=128, P=039A, R=47, H=56. A denotes ten. -/
abbrev entry09 : Entry := ⟨{4,7},{5,6},3,1,0⟩

/-- Pair of column key sets obtained from entry 09 in panel 2. -/
abbrev site09 := entry09.toSheet 2

/-- Twenty-five field coefficients for the stationary test of sheet 09. -/
abbrev zero09 : Block :=
  ![0,0,0,9,5,5,0,5,0,4,7,9,3,2,8,3,5,3,2,8,5,6,5,10,6]

theorem read09_0 : recorded site09 0 = zero09 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first09 : stillQuote zero09 1 ≤ entry09.one := by decide +kernel

theorem second09 : stillQuote zero09 2 ≤ entry09.two := by decide +kernel

theorem paid09 : Paid site09 entry09 :=
  regular_price site09 entry09 zero09 read09_0 (by decide) first09 second09

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
