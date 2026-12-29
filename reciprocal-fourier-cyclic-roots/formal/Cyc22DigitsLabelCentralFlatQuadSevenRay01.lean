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

/-- Frequency input 01: N=01A, P=4678, R=23, H=59. A denotes ten. -/
abbrev entry01 : Entry := ⟨{2,3},{5,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 01 in panel 0. -/
abbrev site01 := entry01.toSheet 0

/-- Twenty-five field coefficients for the stationary test of sheet 01. -/
abbrev zero01 : Block :=
  ![0,0,10,8,0,3,1,10,1,10,10,4,0,10,4,0,0,7,2,0,1,3,2,7,8]

theorem read01_0 : recorded site01 0 = zero01 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first01 : stillQuote zero01 1 ≤ entry01.one := by decide +kernel

theorem second01 : stillQuote zero01 2 ≤ entry01.two := by decide +kernel

theorem paid01 : Paid site01 entry01 :=
  regular_price site01 entry01 zero01 read01_0 (by decide) first01 second01

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
