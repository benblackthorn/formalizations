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

/-- Frequency input 24: N=128, P=359A, R=07, H=46. A denotes ten. -/
abbrev entry24 : Entry := ⟨{0,7},{4,6},0,0,0⟩

/-- Pair of column key sets obtained from entry 24 in panel 7. -/
abbrev site24 := entry24.toSheet 7

/-- Twenty-five field coefficients for the stationary test of sheet 24. -/
abbrev zero24 : Block :=
  ![0,3,6,6,9,7,0,7,6,9,5,9,1,4,7,0,7,2,10,0,7,2,4,7,5]

theorem read24_0 : recorded site24 0 = zero24 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first24 : stillQuote zero24 1 ≤ entry24.one := by decide +kernel

theorem second24 : stillQuote zero24 2 ≤ entry24.two := by decide +kernel

theorem paid24 : Paid site24 entry24 :=
  regular_price site24 entry24 zero24 read24_0 (by decide) first24 second24

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
