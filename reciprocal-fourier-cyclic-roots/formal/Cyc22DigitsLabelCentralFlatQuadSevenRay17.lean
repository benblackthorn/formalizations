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

/-- Frequency input 17: N=128, P=349A, R=06, H=57. A denotes ten. -/
abbrev entry17 : Entry := ⟨{0,6},{5,7},0,0,0⟩

/-- Pair of column key sets obtained from entry 17 in panel 5. -/
abbrev site17 := entry17.toSheet 5

/-- Twenty-five field coefficients for the stationary test of sheet 17. -/
abbrev zero17 : Block :=
  ![0,2,0,3,1,7,3,8,2,3,9,6,2,0,5,0,5,5,3,2,4,2,2,3,1]

theorem read17_0 : recorded site17 0 = zero17 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first17 : stillQuote zero17 1 ≤ entry17.one := by decide +kernel

theorem second17 : stillQuote zero17 2 ≤ entry17.two := by decide +kernel

theorem paid17 : Paid site17 entry17 :=
  regular_price site17 entry17 zero17 read17_0 (by decide) first17 second17

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
