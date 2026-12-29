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

/-- Frequency input 46: N=1A, P=578, R=036, H=249. A denotes ten. -/
abbrev entry46 : Entry := ⟨{0,3,6},{2,4,9},2,1,0⟩

/-- Pair of column key sets obtained from entry 46 in panel 11. -/
abbrev site46 := entry46.toSheet 11

/-- Twenty-five field coefficients for the stationary test of sheet 46. -/
abbrev zero46 : Block :=
  ![0,10,2,8,2,2,4,3,4,2,9,9,9,2,10,10,4,0,0,0,5,8,2,7,3]

theorem read46_0 : recorded site46 0 = zero46 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first46 : stillQuote zero46 1 ≤ entry46.one := by decide +kernel

theorem second46 : stillQuote zero46 2 ≤ entry46.two := by decide +kernel

theorem paid46 : Paid site46 entry46 :=
  regular_price site46 entry46 zero46 read46_0 (by decide) first46 second46

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
