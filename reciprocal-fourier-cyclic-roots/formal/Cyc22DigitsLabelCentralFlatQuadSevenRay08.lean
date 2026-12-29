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

/-- Frequency input 08: N=128, P=039A, R=46, H=57. A denotes ten. -/
abbrev entry08 : Entry := ⟨{4,6},{5,7},0,0,0⟩

/-- Pair of column key sets obtained from entry 08 in panel 2. -/
abbrev site08 := entry08.toSheet 2

/-- Twenty-five field coefficients for the stationary test of sheet 08. -/
abbrev zero08 : Block :=
  ![0,6,5,3,8,1,8,9,3,4,5,7,7,4,8,6,5,9,6,10,2,5,1,6,0]

theorem read08_0 : recorded site08 0 = zero08 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first08 : stillQuote zero08 1 ≤ entry08.one := by decide +kernel

theorem second08 : stillQuote zero08 2 ≤ entry08.two := by decide +kernel

theorem paid08 : Paid site08 entry08 :=
  regular_price site08 entry08 zero08 read08_0 (by decide) first08 second08

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
