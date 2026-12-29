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

/-- Frequency input 31: N=1A, P=268, R=034, H=579. A denotes ten. -/
abbrev entry31 : Entry := ⟨{0,3,4},{5,7,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 31 in panel 10. -/
abbrev site31 := entry31.toSheet 10

/-- Twenty-five field coefficients for the stationary test of sheet 31. -/
abbrev zero31 : Block :=
  ![0,8,2,0,0,6,0,9,1,0,10,0,4,5,5,9,7,4,4,2,4,3,10,8,6]

theorem read31_0 : recorded site31 0 = zero31 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first31 : stillQuote zero31 1 ≤ entry31.one := by decide +kernel

theorem second31 : stillQuote zero31 2 ≤ entry31.two := by decide +kernel

theorem paid31 : Paid site31 entry31 :=
  regular_price site31 entry31 zero31 read31_0 (by decide) first31 second31

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
