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

/-- Frequency input 33: N=1A, P=268, R=037, H=459. A denotes ten. -/
abbrev entry33 : Entry := ⟨{0,3,7},{4,5,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 33 in panel 10. -/
abbrev site33 := entry33.toSheet 10

/-- Twenty-five field coefficients for the stationary test of sheet 33. -/
abbrev zero33 : Block :=
  ![0,2,8,6,6,4,0,3,10,7,0,10,9,1,9,6,7,3,5,3,6,9,7,2,0]

theorem read33_0 : recorded site33 0 = zero33 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first33 : stillQuote zero33 1 ≤ entry33.one := by decide +kernel

theorem second33 : stillQuote zero33 2 ≤ entry33.two := by decide +kernel

theorem paid33 : Paid site33 entry33 :=
  regular_price site33 entry33 zero33 read33_0 (by decide) first33 second33

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
