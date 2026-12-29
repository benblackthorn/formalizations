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

/-- Frequency input 58: N=1A, P=048, R=267, H=359. A denotes ten. -/
abbrev entry58 : Entry := ⟨{2,6,7},{3,5,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 58 in panel 12. -/
abbrev site58 := entry58.toSheet 12

/-- Twenty-five field coefficients for the stationary test of sheet 58. -/
abbrev zero58 : Block :=
  ![0,6,9,10,4,0,0,5,2,7,7,10,9,6,2,1,6,9,7,4,0,0,2,6,10]

theorem read58_0 : recorded site58 0 = zero58 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first58 : stillQuote zero58 1 ≤ entry58.one := by decide +kernel

theorem second58 : stillQuote zero58 2 ≤ entry58.two := by decide +kernel

theorem paid58 : Paid site58 entry58 :=
  regular_price site58 entry58 zero58 read58_0 (by decide) first58 second58

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
