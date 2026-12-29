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

/-- Frequency input 61: N=1A, P=025, R=346, H=789. A denotes ten. -/
abbrev entry61 : Entry := ⟨{3,4,6},{7,8,9},1,0,0⟩

/-- Pair of column key sets obtained from entry 61 in panel 13. -/
abbrev site61 := entry61.toSheet 13

/-- Twenty-five field coefficients for the stationary test of sheet 61. -/
abbrev zero61 : Block :=
  ![0,2,2,3,4,5,10,9,9,1,5,5,1,6,10,7,9,4,1,1,4,8,1,1,1]

theorem read61_0 : recorded site61 0 = zero61 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first61 : stillQuote zero61 1 ≤ entry61.one := by decide +kernel

theorem second61 : stillQuote zero61 2 ≤ entry61.two := by decide +kernel

theorem paid61 : Paid site61 entry61 :=
  regular_price site61 entry61 zero61 read61_0 (by decide) first61 second61

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
