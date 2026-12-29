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

/-- Frequency input 43: N=1A, P=578, R=026, H=349. A denotes ten. -/
abbrev entry43 : Entry := ⟨{0,2,6},{3,4,9},0,1,0⟩

/-- Pair of column key sets obtained from entry 43 in panel 11. -/
abbrev site43 := entry43.toSheet 11

/-- Twenty-five field coefficients for the stationary test of sheet 43. -/
abbrev zero43 : Block :=
  ![0,4,8,4,1,7,6,10,5,0,3,7,0,3,4,8,9,8,4,9,4,0,8,2,3]

theorem read43_0 : recorded site43 0 = zero43 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first43 : stillQuote zero43 1 ≤ entry43.one := by decide +kernel

theorem second43 : stillQuote zero43 2 ≤ entry43.two := by decide +kernel

theorem paid43 : Paid site43 entry43 :=
  regular_price site43 entry43 zero43 read43_0 (by decide) first43 second43

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
