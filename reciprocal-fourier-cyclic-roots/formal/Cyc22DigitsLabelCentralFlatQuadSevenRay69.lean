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

/-- Frequency input 69: N=1A, P=025, R=379, H=468. A denotes ten. -/
abbrev entry69 : Entry := ⟨{3,7,9},{4,6,8},1,2,0⟩

/-- Pair of column key sets obtained from entry 69 in panel 13. -/
abbrev site69 := entry69.toSheet 13

/-- Twenty-five field coefficients for the stationary test of sheet 69. -/
abbrev zero69 : Block :=
  ![0,8,7,8,10,6,1,6,1,2,10,5,8,0,7,3,2,6,6,9,5,3,10,1,5]

theorem read69_0 : recorded site69 0 = zero69 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first69 : stillQuote zero69 1 ≤ entry69.one := by decide +kernel

theorem second69 : stillQuote zero69 2 ≤ entry69.two := by decide +kernel

theorem paid69 : Paid site69 entry69 :=
  regular_price site69 entry69 zero69 read69_0 (by decide) first69 second69

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
