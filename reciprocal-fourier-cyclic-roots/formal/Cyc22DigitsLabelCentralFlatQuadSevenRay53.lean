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

/-- Frequency input 53: N=1A, P=048, R=237, H=569. A denotes ten. -/
abbrev entry53 : Entry := ⟨{2,3,7},{5,6,9},0,1,0⟩

/-- Pair of column key sets obtained from entry 53 in panel 12. -/
abbrev site53 := entry53.toSheet 12

/-- Twenty-five field coefficients for the stationary test of sheet 53. -/
abbrev zero53 : Block :=
  ![0,7,8,3,10,2,10,3,3,6,1,5,1,6,10,9,10,9,9,9,0,4,10,1,10]

theorem read53_0 : recorded site53 0 = zero53 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first53 : stillQuote zero53 1 ≤ entry53.one := by decide +kernel

theorem second53 : stillQuote zero53 2 ≤ entry53.two := by decide +kernel

theorem paid53 : Paid site53 entry53 :=
  regular_price site53 entry53 zero53 read53_0 (by decide) first53 second53

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
