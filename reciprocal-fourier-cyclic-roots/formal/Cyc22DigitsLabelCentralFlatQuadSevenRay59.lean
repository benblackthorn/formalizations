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

/-- Frequency input 59: N=1A, P=048, R=269, H=357. A denotes ten. -/
abbrev entry59 : Entry := ⟨{2,6,9},{3,5,7},1,0,0⟩

/-- Pair of column key sets obtained from entry 59 in panel 12. -/
abbrev site59 := entry59.toSheet 12

/-- Twenty-five field coefficients for the stationary test of sheet 59. -/
abbrev zero59 : Block :=
  ![0,9,6,10,4,10,10,7,6,2,1,4,0,7,2,7,6,7,3,6,2,5,10,6,10]

theorem read59_0 : recorded site59 0 = zero59 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first59 : stillQuote zero59 1 ≤ entry59.one := by decide +kernel

theorem second59 : stillQuote zero59 2 ≤ entry59.two := by decide +kernel

theorem paid59 : Paid site59 entry59 :=
  regular_price site59 entry59 zero59 read59_0 (by decide) first59 second59

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
