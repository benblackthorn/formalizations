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

/-- Frequency input 27: N=128, P=0367, R=4A, H=59. A denotes ten. -/
abbrev entry27 : Entry := ⟨{4,10},{5,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 27 in panel 8. -/
abbrev site27 := entry27.toSheet 8

/-- Twenty-five field coefficients for the stationary test of sheet 27. -/
abbrev zero27 : Block :=
  ![0,9,9,3,1,9,4,9,3,4,8,7,5,8,4,1,5,3,7,2,6,10,0,1,10]

theorem read27_0 : recorded site27 0 = zero27 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first27 : stillQuote zero27 1 ≤ entry27.one := by decide +kernel

theorem second27 : stillQuote zero27 2 ≤ entry27.two := by decide +kernel

theorem paid27 : Paid site27 entry27 :=
  regular_price site27 entry27 zero27 read27_0 (by decide) first27 second27

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
