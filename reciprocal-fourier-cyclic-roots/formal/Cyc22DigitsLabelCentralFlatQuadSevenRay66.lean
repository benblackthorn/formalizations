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

/-- Frequency input 66: N=1A, P=025, R=368, H=479. A denotes ten. -/
abbrev entry66 : Entry := ⟨{3,6,8},{4,7,9},1,0,0⟩

/-- Pair of column key sets obtained from entry 66 in panel 13. -/
abbrev site66 := entry66.toSheet 13

/-- Twenty-five field coefficients for the stationary test of sheet 66. -/
abbrev zero66 : Block :=
  ![0,6,9,10,9,7,3,1,9,5,0,9,10,1,10,8,2,4,0,8,10,7,6,2,7]

theorem read66_0 : recorded site66 0 = zero66 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first66 : stillQuote zero66 1 ≤ entry66.one := by decide +kernel

theorem second66 : stillQuote zero66 2 ≤ entry66.two := by decide +kernel

theorem paid66 : Paid site66 entry66 :=
  regular_price site66 entry66 zero66 read66_0 (by decide) first66 second66

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
