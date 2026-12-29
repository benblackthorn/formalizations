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

/-- Frequency input 51: N=1A, P=048, R=235, H=679. A denotes ten. -/
abbrev entry51 : Entry := ⟨{2,3,5},{6,7,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 51 in panel 12. -/
abbrev site51 := entry51.toSheet 12

/-- Twenty-five field coefficients for the stationary test of sheet 51. -/
abbrev zero51 : Block :=
  ![0,4,0,2,8,0,4,6,1,7,5,0,4,6,1,2,6,0,3,6,6,6,1,7,2]

theorem read51_0 : recorded site51 0 = zero51 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first51 : stillQuote zero51 1 ≤ entry51.one := by decide +kernel

theorem second51 : stillQuote zero51 2 ≤ entry51.two := by decide +kernel

theorem paid51 : Paid site51 entry51 :=
  regular_price site51 entry51 zero51 read51_0 (by decide) first51 second51

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
