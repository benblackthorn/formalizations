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

/-- Frequency input 68: N=1A, P=025, R=378, H=469. A denotes ten. -/
abbrev entry68 : Entry := ⟨{3,7,8},{4,6,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 68 in panel 13. -/
abbrev site68 := entry68.toSheet 13

/-- Twenty-five field coefficients for the stationary test of sheet 68. -/
abbrev zero68 : Block :=
  ![0,7,8,3,5,10,9,9,3,0,1,1,6,0,8,1,6,9,10,3,6,5,3,3,0]

theorem read68_0 : recorded site68 0 = zero68 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first68 : stillQuote zero68 1 ≤ entry68.one := by decide +kernel

theorem second68 : stillQuote zero68 2 ≤ entry68.two := by decide +kernel

theorem paid68 : Paid site68 entry68 :=
  regular_price site68 entry68 zero68 read68_0 (by decide) first68 second68

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
