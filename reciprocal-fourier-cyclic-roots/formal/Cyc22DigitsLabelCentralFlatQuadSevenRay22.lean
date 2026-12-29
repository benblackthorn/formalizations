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

/-- Frequency input 22: N=128, P=359A, R=04, H=67. A denotes ten. -/
abbrev entry22 : Entry := ⟨{0,4},{6,7},0,0,0⟩

/-- Pair of column key sets obtained from entry 22 in panel 7. -/
abbrev site22 := entry22.toSheet 7

/-- Twenty-five field coefficients for the stationary test of sheet 22. -/
abbrev zero22 : Block :=
  ![0,0,9,8,6,3,5,1,4,9,3,10,8,5,7,5,5,5,7,8,9,0,2,7,9]

theorem read22_0 : recorded site22 0 = zero22 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first22 : stillQuote zero22 1 ≤ entry22.one := by decide +kernel

theorem second22 : stillQuote zero22 2 ≤ entry22.two := by decide +kernel

theorem paid22 : Paid site22 entry22 :=
  regular_price site22 entry22 zero22 read22_0 (by decide) first22 second22

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
