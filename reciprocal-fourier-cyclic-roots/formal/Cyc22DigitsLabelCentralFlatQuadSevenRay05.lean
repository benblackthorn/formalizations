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

/-- Frequency input 05: N=01A, P=3789, R=25, H=46. A denotes ten. -/
abbrev entry05 : Entry := ⟨{2,5},{4,6},0,0,0⟩

/-- Pair of column key sets obtained from entry 05 in panel 1. -/
abbrev site05 := entry05.toSheet 1

/-- Twenty-five field coefficients for the stationary test of sheet 05. -/
abbrev zero05 : Block :=
  ![0,5,2,9,8,0,10,0,3,7,6,7,8,2,10,5,5,4,1,2,4,6,2,9,2]

theorem read05_0 : recorded site05 0 = zero05 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first05 : stillQuote zero05 1 ≤ entry05.one := by decide +kernel

theorem second05 : stillQuote zero05 2 ≤ entry05.two := by decide +kernel

theorem paid05 : Paid site05 entry05 :=
  regular_price site05 entry05 zero05 read05_0 (by decide) first05 second05

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
