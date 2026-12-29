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

/-- Frequency input 60: N=1A, P=048, R=279, H=356. A denotes ten. -/
abbrev entry60 : Entry := ⟨{2,7,9},{3,5,6},0,1,0⟩

/-- Pair of column key sets obtained from entry 60 in panel 12. -/
abbrev site60 := entry60.toSheet 12

/-- Twenty-five field coefficients for the stationary test of sheet 60. -/
abbrev zero60 : Block :=
  ![0,5,10,5,6,10,0,3,4,2,5,9,7,7,10,1,5,3,9,8,10,7,7,0,8]

theorem read60_0 : recorded site60 0 = zero60 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first60 : stillQuote zero60 1 ≤ entry60.one := by decide +kernel

theorem second60 : stillQuote zero60 2 ≤ entry60.two := by decide +kernel

theorem paid60 : Paid site60 entry60 :=
  regular_price site60 entry60 zero60 read60_0 (by decide) first60 second60

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
