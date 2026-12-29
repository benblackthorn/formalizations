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

/-- Frequency input 07: N=128, P=039A, R=45, H=67. A denotes ten. -/
abbrev entry07 : Entry := ⟨{4,5},{6,7},0,0,0⟩

/-- Pair of column key sets obtained from entry 07 in panel 2. -/
abbrev site07 := entry07.toSheet 2

/-- Twenty-five field coefficients for the stationary test of sheet 07. -/
abbrev zero07 : Block :=
  ![0,1,10,6,5,9,0,1,0,4,5,8,4,7,4,5,2,9,6,8,7,10,8,8,4]

theorem read07_0 : recorded site07 0 = zero07 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first07 : stillQuote zero07 1 ≤ entry07.one := by decide +kernel

theorem second07 : stillQuote zero07 2 ≤ entry07.two := by decide +kernel

theorem paid07 : Paid site07 entry07 :=
  regular_price site07 entry07 zero07 read07_0 (by decide) first07 second07

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
