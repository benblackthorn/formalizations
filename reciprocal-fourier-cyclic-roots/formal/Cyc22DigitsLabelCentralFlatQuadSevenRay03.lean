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

/-- Frequency input 03: N=01A, P=4678, R=29, H=35. A denotes ten. -/
abbrev entry03 : Entry := ⟨{2,9},{3,5},0,1,0⟩

/-- Pair of column key sets obtained from entry 03 in panel 0. -/
abbrev site03 := entry03.toSheet 0

/-- Twenty-five field coefficients for the stationary test of sheet 03. -/
abbrev zero03 : Block :=
  ![0,3,7,4,4,5,10,8,3,2,6,2,1,10,8,4,4,5,4,4,6,4,3,6,4]

theorem read03_0 : recorded site03 0 = zero03 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first03 : stillQuote zero03 1 ≤ entry03.one := by decide +kernel

theorem second03 : stillQuote zero03 2 ≤ entry03.two := by decide +kernel

theorem paid03 : Paid site03 entry03 :=
  regular_price site03 entry03 zero03 read03_0 (by decide) first03 second03

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
