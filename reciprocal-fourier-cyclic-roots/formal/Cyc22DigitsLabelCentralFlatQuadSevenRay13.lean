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

/-- Frequency input 13: N=128, P=456A, R=03, H=79. A denotes ten. -/
abbrev entry13 : Entry := ⟨{0,3},{7,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 13 in panel 4. -/
abbrev site13 := entry13.toSheet 4

/-- Twenty-five field coefficients for the stationary test of sheet 13. -/
abbrev zero13 : Block :=
  ![0,10,0,9,6,4,10,4,7,7,2,9,8,2,0,2,0,8,4,3,2,7,1,8,7]

theorem read13_0 : recorded site13 0 = zero13 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first13 : stillQuote zero13 1 ≤ entry13.one := by decide +kernel

theorem second13 : stillQuote zero13 2 ≤ entry13.two := by decide +kernel

theorem paid13 : Paid site13 entry13 :=
  regular_price site13 entry13 zero13 read13_0 (by decide) first13 second13

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
