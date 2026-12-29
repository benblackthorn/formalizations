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

/-- Frequency input 44: N=1A, P=578, R=029, H=346. A denotes ten. -/
abbrev entry44 : Entry := ⟨{0,2,9},{3,4,6},0,0,0⟩

/-- Pair of column key sets obtained from entry 44 in panel 11. -/
abbrev site44 := entry44.toSheet 11

/-- Twenty-five field coefficients for the stationary test of sheet 44. -/
abbrev zero44 : Block :=
  ![0,0,1,4,4,2,3,9,1,0,2,6,10,3,2,7,10,0,10,9,6,7,9,9,9]

theorem read44_0 : recorded site44 0 = zero44 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first44 : stillQuote zero44 1 ≤ entry44.one := by decide +kernel

theorem second44 : stillQuote zero44 2 ≤ entry44.two := by decide +kernel

theorem paid44 : Paid site44 entry44 :=
  regular_price site44 entry44 zero44 read44_0 (by decide) first44 second44

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
