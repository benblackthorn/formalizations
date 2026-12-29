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

/-- Frequency input 11: N=128, P=0469, R=37, H=5A. A denotes ten. -/
abbrev entry11 : Entry := ⟨{3,7},{5,10},0,0,0⟩

/-- Pair of column key sets obtained from entry 11 in panel 3. -/
abbrev site11 := entry11.toSheet 3

/-- Twenty-five field coefficients for the stationary test of sheet 11. -/
abbrev zero11 : Block :=
  ![0,8,0,9,2,3,5,6,3,1,5,6,0,6,1,4,3,9,5,0,10,7,10,3,7]

theorem read11_0 : recorded site11 0 = zero11 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first11 : stillQuote zero11 1 ≤ entry11.one := by decide +kernel

theorem second11 : stillQuote zero11 2 ≤ entry11.two := by decide +kernel

theorem paid11 : Paid site11 entry11 :=
  regular_price site11 entry11 zero11 read11_0 (by decide) first11 second11

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
