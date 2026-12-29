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

/-- Frequency input 18: N=128, P=349A, R=07, H=56. A denotes ten. -/
abbrev entry18 : Entry := ⟨{0,7},{5,6},2,1,0⟩

/-- Pair of column key sets obtained from entry 18 in panel 5. -/
abbrev site18 := entry18.toSheet 5

/-- Twenty-five field coefficients for the stationary test of sheet 18. -/
abbrev zero18 : Block :=
  ![0,9,4,6,7,6,2,5,2,3,4,9,1,3,1,7,8,7,8,8,4,8,9,1,7]

theorem read18_0 : recorded site18 0 = zero18 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first18 : stillQuote zero18 1 ≤ entry18.one := by decide +kernel

theorem second18 : stillQuote zero18 2 ≤ entry18.two := by decide +kernel

theorem paid18 : Paid site18 entry18 :=
  regular_price site18 entry18 zero18 read18_0 (by decide) first18 second18

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
