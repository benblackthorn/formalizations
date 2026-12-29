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

/-- Frequency input 10: N=128, P=0469, R=35, H=7A. A denotes ten. -/
abbrev entry10 : Entry := ⟨{3,5},{7,10},0,1,0⟩

/-- Pair of column key sets obtained from entry 10 in panel 3. -/
abbrev site10 := entry10.toSheet 3

/-- Twenty-five field coefficients for the stationary test of sheet 10. -/
abbrev zero10 : Block :=
  ![0,9,10,2,0,9,7,8,3,9,3,9,9,8,2,1,3,2,4,10,5,0,8,7,9]

theorem read10_0 : recorded site10 0 = zero10 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first10 : stillQuote zero10 1 ≤ entry10.one := by decide +kernel

theorem second10 : stillQuote zero10 2 ≤ entry10.two := by decide +kernel

theorem paid10 : Paid site10 entry10 :=
  regular_price site10 entry10 zero10 read10_0 (by decide) first10 second10

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
