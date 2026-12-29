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

/-- Frequency input 04: N=01A, P=3789, R=24, H=56. A denotes ten. -/
abbrev entry04 : Entry := ⟨{2,4},{5,6},2,0,0⟩

/-- Pair of column key sets obtained from entry 04 in panel 1. -/
abbrev site04 := entry04.toSheet 1

/-- Twenty-five field coefficients for the stationary test of sheet 04. -/
abbrev zero04 : Block :=
  ![0,6,1,6,0,7,8,4,5,8,4,2,1,4,2,8,5,6,6,5,4,5,10,2,7]

theorem read04_0 : recorded site04 0 = zero04 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first04 : stillQuote zero04 1 ≤ entry04.one := by decide +kernel

theorem second04 : stillQuote zero04 2 ≤ entry04.two := by decide +kernel

theorem paid04 : Paid site04 entry04 :=
  regular_price site04 entry04 zero04 read04_0 (by decide) first04 second04

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
