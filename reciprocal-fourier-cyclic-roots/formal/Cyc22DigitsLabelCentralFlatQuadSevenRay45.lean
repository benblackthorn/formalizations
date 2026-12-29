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

/-- Frequency input 45: N=1A, P=578, R=034, H=269. A denotes ten. -/
abbrev entry45 : Entry := ⟨{0,3,4},{2,6,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 45 in panel 11. -/
abbrev site45 := entry45.toSheet 11

/-- Twenty-five field coefficients for the stationary test of sheet 45. -/
abbrev zero45 : Block :=
  ![0,9,3,0,4,1,1,1,9,5,4,10,7,2,9,8,6,10,5,4,1,4,1,5,6]

theorem read45_0 : recorded site45 0 = zero45 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first45 : stillQuote zero45 1 ≤ entry45.one := by decide +kernel

theorem second45 : stillQuote zero45 2 ≤ entry45.two := by decide +kernel

theorem paid45 : Paid site45 entry45 :=
  regular_price site45 entry45 zero45 read45_0 (by decide) first45 second45

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
