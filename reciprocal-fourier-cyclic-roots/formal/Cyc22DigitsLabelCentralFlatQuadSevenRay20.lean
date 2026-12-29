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

/-- Frequency input 20: N=128, P=379A, R=05, H=46. A denotes ten. -/
abbrev entry20 : Entry := ⟨{0,5},{4,6},0,0,0⟩

/-- Pair of column key sets obtained from entry 20 in panel 6. -/
abbrev site20 := entry20.toSheet 6

/-- Twenty-five field coefficients for the stationary test of sheet 20. -/
abbrev zero20 : Block :=
  ![0,5,0,9,3,10,2,7,5,7,2,9,4,2,8,7,1,2,1,4,10,7,0,4,0]

theorem read20_0 : recorded site20 0 = zero20 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first20 : stillQuote zero20 1 ≤ entry20.one := by decide +kernel

theorem second20 : stillQuote zero20 2 ≤ entry20.two := by decide +kernel

theorem paid20 : Paid site20 entry20 :=
  regular_price site20 entry20 zero20 read20_0 (by decide) first20 second20

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
