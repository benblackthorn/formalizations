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

/-- Frequency input 38: N=1A, P=268, R=057, H=349. A denotes ten. -/
abbrev entry38 : Entry := ⟨{0,5,7},{3,4,9},1,2,0⟩

/-- Pair of column key sets obtained from entry 38 in panel 10. -/
abbrev site38 := entry38.toSheet 10

/-- Twenty-five field coefficients for the stationary test of sheet 38. -/
abbrev zero38 : Block :=
  ![0,9,1,10,7,1,6,3,6,2,5,4,10,8,4,4,2,5,5,2,9,3,9,0,1]

theorem read38_0 : recorded site38 0 = zero38 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first38 : stillQuote zero38 1 ≤ entry38.one := by decide +kernel

theorem second38 : stillQuote zero38 2 ≤ entry38.two := by decide +kernel

theorem paid38 : Paid site38 entry38 :=
  regular_price site38 entry38 zero38 read38_0 (by decide) first38 second38

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
