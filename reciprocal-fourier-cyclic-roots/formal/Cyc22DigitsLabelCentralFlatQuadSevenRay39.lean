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

/-- Frequency input 39: N=1A, P=268, R=059, H=347. A denotes ten. -/
abbrev entry39 : Entry := ⟨{0,5,9},{3,4,7},0,0,0⟩

/-- Pair of column key sets obtained from entry 39 in panel 10. -/
abbrev site39 := entry39.toSheet 10

/-- Twenty-five field coefficients for the stationary test of sheet 39. -/
abbrev zero39 : Block :=
  ![0,5,5,6,2,0,4,3,5,4,3,8,6,0,5,4,8,7,5,5,5,1,6,5,0]

theorem read39_0 : recorded site39 0 = zero39 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first39 : stillQuote zero39 1 ≤ entry39.one := by decide +kernel

theorem second39 : stillQuote zero39 2 ≤ entry39.two := by decide +kernel

theorem paid39 : Paid site39 entry39 :=
  regular_price site39 entry39 zero39 read39_0 (by decide) first39 second39

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
