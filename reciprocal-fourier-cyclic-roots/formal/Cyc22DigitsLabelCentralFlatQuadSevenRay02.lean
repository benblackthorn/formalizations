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

/-- Frequency input 02: N=01A, P=4678, R=25, H=39. A denotes ten. -/
abbrev entry02 : Entry := ⟨{2,5},{3,9},0,1,0⟩

/-- Pair of column key sets obtained from entry 02 in panel 0. -/
abbrev site02 := entry02.toSheet 0

/-- Twenty-five field coefficients for the stationary test of sheet 02. -/
abbrev zero02 : Block :=
  ![0,1,9,6,3,0,6,2,7,5,3,2,1,10,7,2,5,9,7,5,4,8,10,8,6]

theorem read02_0 : recorded site02 0 = zero02 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first02 : stillQuote zero02 1 ≤ entry02.one := by decide +kernel

theorem second02 : stillQuote zero02 2 ≤ entry02.two := by decide +kernel

theorem paid02 : Paid site02 entry02 :=
  regular_price site02 entry02 zero02 read02_0 (by decide) first02 second02

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
