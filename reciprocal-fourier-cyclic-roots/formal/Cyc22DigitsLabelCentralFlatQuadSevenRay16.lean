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

/-- Frequency input 16: N=128, P=349A, R=05, H=67. A denotes ten. -/
abbrev entry16 : Entry := ⟨{0,5},{6,7},0,0,0⟩

/-- Pair of column key sets obtained from entry 16 in panel 5. -/
abbrev site16 := entry16.toSheet 5

/-- Twenty-five field coefficients for the stationary test of sheet 16. -/
abbrev zero16 : Block :=
  ![0,6,7,6,2,9,6,5,7,3,5,5,1,1,2,10,8,1,7,1,5,6,1,3,8]

theorem read16_0 : recorded site16 0 = zero16 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first16 : stillQuote zero16 1 ≤ entry16.one := by decide +kernel

theorem second16 : stillQuote zero16 2 ≤ entry16.two := by decide +kernel

theorem paid16 : Paid site16 entry16 :=
  regular_price site16 entry16 zero16 read16_0 (by decide) first16 second16

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
