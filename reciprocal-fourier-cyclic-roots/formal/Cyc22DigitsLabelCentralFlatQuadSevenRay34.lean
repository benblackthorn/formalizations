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

/-- Frequency input 34: N=1A, P=268, R=039, H=457. A denotes ten. -/
abbrev entry34 : Entry := ⟨{0,3,9},{4,5,7},0,0,0⟩

/-- Pair of column key sets obtained from entry 34 in panel 10. -/
abbrev site34 := entry34.toSheet 10

/-- Twenty-five field coefficients for the stationary test of sheet 34. -/
abbrev zero34 : Block :=
  ![0,9,1,3,0,2,6,3,9,8,7,5,8,4,0,4,8,8,9,9,4,0,6,6,10]

theorem read34_0 : recorded site34 0 = zero34 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first34 : stillQuote zero34 1 ≤ entry34.one := by decide +kernel

theorem second34 : stillQuote zero34 2 ≤ entry34.two := by decide +kernel

theorem paid34 : Paid site34 entry34 :=
  regular_price site34 entry34 zero34 read34_0 (by decide) first34 second34

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
