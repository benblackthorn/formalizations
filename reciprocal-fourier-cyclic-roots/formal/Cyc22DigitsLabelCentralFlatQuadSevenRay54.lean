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

/-- Frequency input 54: N=1A, P=048, R=239, H=567. A denotes ten. -/
abbrev entry54 : Entry := ⟨{2,3,9},{5,6,7},0,0,0⟩

/-- Pair of column key sets obtained from entry 54 in panel 12. -/
abbrev site54 := entry54.toSheet 12

/-- Twenty-five field coefficients for the stationary test of sheet 54. -/
abbrev zero54 : Block :=
  ![0,10,5,6,7,9,0,7,2,9,8,8,2,0,3,10,2,3,9,4,5,3,0,8,2]

theorem read54_0 : recorded site54 0 = zero54 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first54 : stillQuote zero54 1 ≤ entry54.one := by decide +kernel

theorem second54 : stillQuote zero54 2 ≤ entry54.two := by decide +kernel

theorem paid54 : Paid site54 entry54 :=
  regular_price site54 entry54 zero54 read54_0 (by decide) first54 second54

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
