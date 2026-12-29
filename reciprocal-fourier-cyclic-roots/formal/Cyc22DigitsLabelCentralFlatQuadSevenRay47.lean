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

/-- Frequency input 47: N=1A, P=578, R=039, H=246. A denotes ten. -/
abbrev entry47 : Entry := ⟨{0,3,9},{2,4,6},1,0,0⟩

/-- Pair of column key sets obtained from entry 47 in panel 11. -/
abbrev site47 := entry47.toSheet 11

/-- Twenty-five field coefficients for the stationary test of sheet 47. -/
abbrev zero47 : Block :=
  ![0,6,6,2,0,2,5,1,8,5,8,8,9,6,6,4,1,3,7,4,0,5,0,9,5]

theorem read47_0 : recorded site47 0 = zero47 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first47 : stillQuote zero47 1 ≤ entry47.one := by decide +kernel

theorem second47 : stillQuote zero47 2 ≤ entry47.two := by decide +kernel

theorem paid47 : Paid site47 entry47 :=
  regular_price site47 entry47 zero47 read47_0 (by decide) first47 second47

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
