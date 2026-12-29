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

/-- Frequency input 40: N=1A, P=268, R=079, H=345. A denotes ten. -/
abbrev entry40 : Entry := ⟨{0,7,9},{3,4,5},0,1,0⟩

/-- Pair of column key sets obtained from entry 40 in panel 10. -/
abbrev site40 := entry40.toSheet 10

/-- Twenty-five field coefficients for the stationary test of sheet 40. -/
abbrev zero40 : Block :=
  ![0,1,9,10,7,6,0,2,2,4,2,1,0,0,7,7,8,7,10,10,1,7,4,1,8]

theorem read40_0 : recorded site40 0 = zero40 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first40 : stillQuote zero40 1 ≤ entry40.one := by decide +kernel

theorem second40 : stillQuote zero40 2 ≤ entry40.two := by decide +kernel

theorem paid40 : Paid site40 entry40 :=
  regular_price site40 entry40 zero40 read40_0 (by decide) first40 second40

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
