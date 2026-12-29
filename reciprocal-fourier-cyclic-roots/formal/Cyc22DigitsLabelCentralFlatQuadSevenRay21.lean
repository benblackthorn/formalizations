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

/-- Frequency input 21: N=128, P=379A, R=06, H=45. A denotes ten. -/
abbrev entry21 : Entry := ⟨{0,6},{4,5},0,0,0⟩

/-- Pair of column key sets obtained from entry 21 in panel 6. -/
abbrev site21 := entry21.toSheet 6

/-- Twenty-five field coefficients for the stationary test of sheet 21. -/
abbrev zero21 : Block :=
  ![0,4,1,7,6,4,4,5,1,7,10,4,1,5,9,2,2,3,6,9,7,6,5,7,9]

theorem read21_0 : recorded site21 0 = zero21 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first21 : stillQuote zero21 1 ≤ entry21.one := by decide +kernel

theorem second21 : stillQuote zero21 2 ≤ entry21.two := by decide +kernel

theorem paid21 : Paid site21 entry21 :=
  regular_price site21 entry21 zero21 read21_0 (by decide) first21 second21

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
