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

/-- Frequency input 30: N=128, P=369A, R=07, H=45. A denotes ten. -/
abbrev entry30 : Entry := ⟨{0,7},{4,5},0,0,0⟩

/-- Pair of column key sets obtained from entry 30 in panel 9. -/
abbrev site30 := entry30.toSheet 9

/-- Twenty-five field coefficients for the stationary test of sheet 30. -/
abbrev zero30 : Block :=
  ![0,0,4,5,1,9,1,2,3,5,0,7,10,5,0,9,3,5,1,6,5,3,2,4,1]

theorem read30_0 : recorded site30 0 = zero30 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first30 : stillQuote zero30 1 ≤ entry30.one := by decide +kernel

theorem second30 : stillQuote zero30 2 ≤ entry30.two := by decide +kernel

theorem paid30 : Paid site30 entry30 :=
  regular_price site30 entry30 zero30 read30_0 (by decide) first30 second30

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
