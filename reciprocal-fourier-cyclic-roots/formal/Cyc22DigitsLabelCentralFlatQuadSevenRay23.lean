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

/-- Frequency input 23: N=128, P=359A, R=06, H=47. A denotes ten. -/
abbrev entry23 : Entry := ⟨{0,6},{4,7},0,1,0⟩

/-- Pair of column key sets obtained from entry 23 in panel 7. -/
abbrev site23 := entry23.toSheet 7

/-- Twenty-five field coefficients for the stationary test of sheet 23. -/
abbrev zero23 : Block :=
  ![0,2,7,10,7,3,0,10,3,9,8,0,8,8,4,3,2,5,5,8,3,2,5,0,1]

theorem read23_0 : recorded site23 0 = zero23 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first23 : stillQuote zero23 1 ≤ entry23.one := by decide +kernel

theorem second23 : stillQuote zero23 2 ≤ entry23.two := by decide +kernel

theorem paid23 : Paid site23 entry23 :=
  regular_price site23 entry23 zero23 read23_0 (by decide) first23 second23

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
