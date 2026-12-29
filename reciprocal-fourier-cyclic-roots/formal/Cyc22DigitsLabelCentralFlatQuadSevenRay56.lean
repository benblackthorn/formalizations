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

/-- Frequency input 56: N=1A, P=048, R=257, H=369. A denotes ten. -/
abbrev entry56 : Entry := ⟨{2,5,7},{3,6,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 56 in panel 12. -/
abbrev site56 := entry56.toSheet 12

/-- Twenty-five field coefficients for the stationary test of sheet 56. -/
abbrev zero56 : Block :=
  ![0,10,5,9,10,8,3,6,4,8,4,10,7,0,8,1,8,6,7,0,3,10,4,10,3]

theorem read56_0 : recorded site56 0 = zero56 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first56 : stillQuote zero56 1 ≤ entry56.one := by decide +kernel

theorem second56 : stillQuote zero56 2 ≤ entry56.two := by decide +kernel

theorem paid56 : Paid site56 entry56 :=
  regular_price site56 entry56 zero56 read56_0 (by decide) first56 second56

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
