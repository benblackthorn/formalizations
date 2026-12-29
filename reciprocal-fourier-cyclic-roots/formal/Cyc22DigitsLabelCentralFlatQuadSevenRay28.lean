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

/-- Frequency input 28: N=128, P=369A, R=04, H=57. A denotes ten. -/
abbrev entry28 : Entry := ⟨{0,4},{5,7},0,0,0⟩

/-- Pair of column key sets obtained from entry 28 in panel 9. -/
abbrev site28 := entry28.toSheet 9

/-- Twenty-five field coefficients for the stationary test of sheet 28. -/
abbrev zero28 : Block :=
  ![0,5,10,1,7,1,0,1,10,5,3,4,7,3,6,3,8,0,7,4,9,10,2,10,3]

theorem read28_0 : recorded site28 0 = zero28 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first28 : stillQuote zero28 1 ≤ entry28.one := by decide +kernel

theorem second28 : stillQuote zero28 2 ≤ entry28.two := by decide +kernel

theorem paid28 : Paid site28 entry28 :=
  regular_price site28 entry28 zero28 read28_0 (by decide) first28 second28

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
