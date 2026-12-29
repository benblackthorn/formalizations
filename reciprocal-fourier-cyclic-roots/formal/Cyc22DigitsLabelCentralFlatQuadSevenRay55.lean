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

/-- Frequency input 55: N=1A, P=048, R=256, H=379. A denotes ten. -/
abbrev entry55 : Entry := ⟨{2,5,6},{3,7,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 55 in panel 12. -/
abbrev site55 := entry55.toSheet 12

/-- Twenty-five field coefficients for the stationary test of sheet 55. -/
abbrev zero55 : Block :=
  ![0,3,1,1,10,1,3,8,0,7,5,0,9,5,8,5,3,1,3,1,1,5,7,6,5]

theorem read55_0 : recorded site55 0 = zero55 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first55 : stillQuote zero55 1 ≤ entry55.one := by decide +kernel

theorem second55 : stillQuote zero55 2 ≤ entry55.two := by decide +kernel

theorem paid55 : Paid site55 entry55 :=
  regular_price site55 entry55 zero55 read55_0 (by decide) first55 second55

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
