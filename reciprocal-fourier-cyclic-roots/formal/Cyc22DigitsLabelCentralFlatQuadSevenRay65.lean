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

/-- Frequency input 65: N=1A, P=025, R=367, H=489. A denotes ten. -/
abbrev entry65 : Entry := ⟨{3,6,7},{4,8,9},0,1,0⟩

/-- Pair of column key sets obtained from entry 65 in panel 13. -/
abbrev site65 := entry65.toSheet 13

/-- Twenty-five field coefficients for the stationary test of sheet 65. -/
abbrev zero65 : Block :=
  ![0,5,10,5,9,3,1,2,2,8,7,2,8,6,9,5,0,10,5,0,6,5,10,6,7]

theorem read65_0 : recorded site65 0 = zero65 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first65 : stillQuote zero65 1 ≤ entry65.one := by decide +kernel

theorem second65 : stillQuote zero65 2 ≤ entry65.two := by decide +kernel

theorem paid65 : Paid site65 entry65 :=
  regular_price site65 entry65 zero65 read65_0 (by decide) first65 second65

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
