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

/-- Frequency input 12: N=128, P=0469, R=3A, H=57. A denotes ten. -/
abbrev entry12 : Entry := ⟨{3,10},{5,7},0,0,0⟩

/-- Pair of column key sets obtained from entry 12 in panel 3. -/
abbrev site12 := entry12.toSheet 3

/-- Twenty-five field coefficients for the stationary test of sheet 12. -/
abbrev zero12 : Block :=
  ![0,1,7,10,4,10,3,5,1,7,8,9,6,3,1,9,2,6,0,3,9,0,7,5,6]

theorem read12_0 : recorded site12 0 = zero12 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first12 : stillQuote zero12 1 ≤ entry12.one := by decide +kernel

theorem second12 : stillQuote zero12 2 ≤ entry12.two := by decide +kernel

theorem paid12 : Paid site12 entry12 :=
  regular_price site12 entry12 zero12 read12_0 (by decide) first12 second12

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
