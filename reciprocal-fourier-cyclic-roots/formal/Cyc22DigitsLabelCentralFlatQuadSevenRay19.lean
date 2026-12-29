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

/-- Frequency input 19: N=128, P=379A, R=04, H=56. A denotes ten. -/
abbrev entry19 : Entry := ⟨{0,4},{5,6},2,1,0⟩

/-- Pair of column key sets obtained from entry 19 in panel 6. -/
abbrev site19 := entry19.toSheet 6

/-- Twenty-five field coefficients for the stationary test of sheet 19. -/
abbrev zero19 : Block :=
  ![0,6,10,7,10,2,5,5,5,7,0,9,1,0,7,2,6,10,6,9,4,5,4,6,3]

theorem read19_0 : recorded site19 0 = zero19 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first19 : stillQuote zero19 1 ≤ entry19.one := by decide +kernel

theorem second19 : stillQuote zero19 2 ≤ entry19.two := by decide +kernel

theorem paid19 : Paid site19 entry19 :=
  regular_price site19 entry19 zero19 read19_0 (by decide) first19 second19

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
