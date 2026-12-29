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

/-- Frequency input 25: N=128, P=0367, R=45, H=9A. A denotes ten. -/
abbrev entry25 : Entry := ⟨{4,5},{9,10},1,0,0⟩

/-- Pair of column key sets obtained from entry 25 in panel 8. -/
abbrev site25 := entry25.toSheet 8

/-- Twenty-five field coefficients for the stationary test of sheet 25. -/
abbrev zero25 : Block :=
  ![0,3,4,8,5,4,8,3,10,2,4,7,3,4,10,4,1,1,7,8,9,7,7,1,8]

theorem read25_0 : recorded site25 0 = zero25 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first25 : stillQuote zero25 1 ≤ entry25.one := by decide +kernel

theorem second25 : stillQuote zero25 2 ≤ entry25.two := by decide +kernel

theorem paid25 : Paid site25 entry25 :=
  regular_price site25 entry25 zero25 read25_0 (by decide) first25 second25

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
