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

/-- Frequency input 41: N=1A, P=578, R=023, H=469. A denotes ten. -/
abbrev entry41 : Entry := ⟨{0,2,3},{4,6,9},2,0,0⟩

/-- Pair of column key sets obtained from entry 41 in panel 11. -/
abbrev site41 := entry41.toSheet 11

/-- Twenty-five field coefficients for the stationary test of sheet 41. -/
abbrev zero41 : Block :=
  ![0,8,4,0,8,0,1,0,3,8,10,7,4,5,6,9,3,1,2,7,4,7,2,2,5]

theorem read41_0 : recorded site41 0 = zero41 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first41 : stillQuote zero41 1 ≤ entry41.one := by decide +kernel

theorem second41 : stillQuote zero41 2 ≤ entry41.two := by decide +kernel

theorem paid41 : Paid site41 entry41 :=
  regular_price site41 entry41 zero41 read41_0 (by decide) first41 second41

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
