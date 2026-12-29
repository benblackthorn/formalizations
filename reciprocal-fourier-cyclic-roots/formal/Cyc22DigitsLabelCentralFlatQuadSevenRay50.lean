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

/-- Frequency input 50: N=1A, P=578, R=069, H=234. A denotes ten. -/
abbrev entry50 : Entry := ⟨{0,6,9},{2,3,4},1,0,0⟩

/-- Pair of column key sets obtained from entry 50 in panel 11. -/
abbrev site50 := entry50.toSheet 11

/-- Twenty-five field coefficients for the stationary test of sheet 50. -/
abbrev zero50 : Block :=
  ![0,2,10,8,2,0,5,4,0,7,10,10,10,1,8,8,6,3,3,5,9,2,4,1,2]

theorem read50_0 : recorded site50 0 = zero50 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first50 : stillQuote zero50 1 ≤ entry50.one := by decide +kernel

theorem second50 : stillQuote zero50 2 ≤ entry50.two := by decide +kernel

theorem paid50 : Paid site50 entry50 :=
  regular_price site50 entry50 zero50 read50_0 (by decide) first50 second50

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
