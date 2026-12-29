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

/-- Frequency input 52: N=1A, P=048, R=236, H=579. A denotes ten. -/
abbrev entry52 : Entry := ⟨{2,3,6},{5,7,9},0,0,0⟩

/-- Pair of column key sets obtained from entry 52 in panel 12. -/
abbrev site52 := entry52.toSheet 12

/-- Twenty-five field coefficients for the stationary test of sheet 52. -/
abbrev zero52 : Block :=
  ![0,0,4,5,0,5,7,5,10,9,2,6,2,6,7,1,3,5,5,2,6,5,6,9,7]

theorem read52_0 : recorded site52 0 = zero52 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first52 : stillQuote zero52 1 ≤ entry52.one := by decide +kernel

theorem second52 : stillQuote zero52 2 ≤ entry52.two := by decide +kernel

theorem paid52 : Paid site52 entry52 :=
  regular_price site52 entry52 zero52 read52_0 (by decide) first52 second52

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
