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

/-- Frequency input 14: N=128, P=456A, R=07, H=39. A denotes ten. -/
abbrev entry14 : Entry := ⟨{0,7},{3,9},0,1,0⟩

/-- Pair of column key sets obtained from entry 14 in panel 4. -/
abbrev site14 := entry14.toSheet 4

/-- Twenty-five field coefficients for the stationary test of sheet 14. -/
abbrev zero14 : Block :=
  ![0,1,9,7,9,8,7,0,10,2,5,5,2,3,5,4,8,4,0,1,9,2,0,4,9]

theorem read14_0 : recorded site14 0 = zero14 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first14 : stillQuote zero14 1 ≤ entry14.one := by decide +kernel

theorem second14 : stillQuote zero14 2 ≤ entry14.two := by decide +kernel

theorem paid14 : Paid site14 entry14 :=
  regular_price site14 entry14 zero14 read14_0 (by decide) first14 second14

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
