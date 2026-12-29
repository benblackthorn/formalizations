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

/-- Frequency input 48: N=1A, P=578, R=046, H=239. A denotes ten. -/
abbrev entry48 : Entry := ⟨{0,4,6},{2,3,9},1,0,0⟩

/-- Pair of column key sets obtained from entry 48 in panel 11. -/
abbrev site48 := entry48.toSheet 11

/-- Twenty-five field coefficients for the stationary test of sheet 48. -/
abbrev zero48 : Block :=
  ![0,5,7,3,9,10,1,8,2,4,9,9,9,0,9,9,4,7,6,5,3,0,7,4,7]

theorem read48_0 : recorded site48 0 = zero48 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first48 : stillQuote zero48 1 ≤ entry48.one := by decide +kernel

theorem second48 : stillQuote zero48 2 ≤ entry48.two := by decide +kernel

theorem paid48 : Paid site48 entry48 :=
  regular_price site48 entry48 zero48 read48_0 (by decide) first48 second48

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
