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

/-- Frequency input 67: N=1A, P=025, R=369, H=478. A denotes ten. -/
abbrev entry67 : Entry := ⟨{3,6,9},{4,7,8},0,1,0⟩

/-- Pair of column key sets obtained from entry 67 in panel 13. -/
abbrev site67 := entry67.toSheet 13

/-- Twenty-five field coefficients for the stationary test of sheet 67. -/
abbrev zero67 : Block :=
  ![0,7,8,8,10,1,0,8,4,6,8,3,1,3,4,4,3,5,6,0,9,0,2,10,7]

theorem read67_0 : recorded site67 0 = zero67 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first67 : stillQuote zero67 1 ≤ entry67.one := by decide +kernel

theorem second67 : stillQuote zero67 2 ≤ entry67.two := by decide +kernel

theorem paid67 : Paid site67 entry67 :=
  regular_price site67 entry67 zero67 read67_0 (by decide) first67 second67

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
