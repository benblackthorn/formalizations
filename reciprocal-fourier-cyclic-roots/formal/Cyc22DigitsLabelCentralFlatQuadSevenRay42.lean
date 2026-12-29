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

/-- Frequency input 42: N=1A, P=578, R=024, H=369. A denotes ten. -/
abbrev entry42 : Entry := ⟨{0,2,4},{3,6,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 42 in panel 11. -/
abbrev site42 := entry42.toSheet 11

/-- Twenty-five field coefficients for the stationary test of sheet 42. -/
abbrev zero42 : Block :=
  ![0,3,9,3,7,3,5,7,7,9,5,1,3,0,10,2,5,5,0,4,0,0,0,5,1]

theorem read42_0 : recorded site42 0 = zero42 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first42 : stillQuote zero42 1 ≤ entry42.one := by decide +kernel

theorem second42 : stillQuote zero42 2 ≤ entry42.two := by decide +kernel

theorem paid42 : Paid site42 entry42 :=
  regular_price site42 entry42 zero42 read42_0 (by decide) first42 second42

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
