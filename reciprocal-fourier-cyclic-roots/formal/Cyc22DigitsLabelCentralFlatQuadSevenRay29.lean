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

/-- Frequency input 29: N=128, P=369A, R=05, H=47. A denotes ten. -/
abbrev entry29 : Entry := ⟨{0,5},{4,7},0,1,0⟩

/-- Pair of column key sets obtained from entry 29 in panel 9. -/
abbrev site29 := entry29.toSheet 9

/-- Twenty-five field coefficients for the stationary test of sheet 29. -/
abbrev zero29 : Block :=
  ![0,7,8,9,3,9,0,6,5,5,2,1,10,0,1,0,8,0,10,0,5,9,5,9,5]

theorem read29_0 : recorded site29 0 = zero29 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first29 : stillQuote zero29 1 ≤ entry29.one := by decide +kernel

theorem second29 : stillQuote zero29 2 ≤ entry29.two := by decide +kernel

theorem paid29 : Paid site29 entry29 :=
  regular_price site29 entry29 zero29 read29_0 (by decide) first29 second29

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
