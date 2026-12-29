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

/-- Frequency input 26: N=128, P=0367, R=49, H=5A. A denotes ten. -/
abbrev entry26 : Entry := ⟨{4,9},{5,10},0,0,0⟩

/-- Pair of column key sets obtained from entry 26 in panel 8. -/
abbrev site26 := entry26.toSheet 8

/-- Twenty-five field coefficients for the stationary test of sheet 26. -/
abbrev zero26 : Block :=
  ![0,10,8,1,6,0,7,7,0,7,2,2,7,9,2,8,8,7,5,3,4,7,1,7,6]

theorem read26_0 : recorded site26 0 = zero26 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first26 : stillQuote zero26 1 ≤ entry26.one := by decide +kernel

theorem second26 : stillQuote zero26 2 ≤ entry26.two := by decide +kernel

theorem paid26 : Paid site26 entry26 :=
  regular_price site26 entry26 zero26 read26_0 (by decide) first26 second26

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
