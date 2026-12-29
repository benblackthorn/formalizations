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

/-- Frequency input 36: N=1A, P=268, R=047, H=359. A denotes ten. -/
abbrev entry36 : Entry := ⟨{0,4,7},{3,5,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 36 in panel 10. -/
abbrev site36 := entry36.toSheet 10

/-- Twenty-five field coefficients for the stationary test of sheet 36. -/
abbrev zero36 : Block :=
  ![0,0,10,1,2,2,3,9,8,1,5,7,1,1,3,4,3,5,8,10,5,4,9,0,2]

theorem read36_0 : recorded site36 0 = zero36 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first36 : stillQuote zero36 1 ≤ entry36.one := by decide +kernel

theorem second36 : stillQuote zero36 2 ≤ entry36.two := by decide +kernel

theorem paid36 : Paid site36 entry36 :=
  regular_price site36 entry36 zero36 read36_0 (by decide) first36 second36

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
