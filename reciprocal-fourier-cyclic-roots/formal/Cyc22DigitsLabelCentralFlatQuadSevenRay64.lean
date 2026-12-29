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

/-- Frequency input 64: N=1A, P=025, R=349, H=678. A denotes ten. -/
abbrev entry64 : Entry := ⟨{3,4,9},{6,7,8},0,1,0⟩

/-- Pair of column key sets obtained from entry 64 in panel 13. -/
abbrev site64 := entry64.toSheet 13

/-- Twenty-five field coefficients for the stationary test of sheet 64. -/
abbrev zero64 : Block :=
  ![0,5,10,9,2,7,7,2,8,10,1,4,1,2,9,0,5,6,1,2,6,4,7,5,9]

theorem read64_0 : recorded site64 0 = zero64 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first64 : stillQuote zero64 1 ≤ entry64.one := by decide +kernel

theorem second64 : stillQuote zero64 2 ≤ entry64.two := by decide +kernel

theorem paid64 : Paid site64 entry64 :=
  regular_price site64 entry64 zero64 read64_0 (by decide) first64 second64

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
