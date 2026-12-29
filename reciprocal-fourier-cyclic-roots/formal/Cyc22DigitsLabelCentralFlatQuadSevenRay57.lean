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

/-- Frequency input 57: N=1A, P=048, R=259, H=367. A denotes ten. -/
abbrev entry57 : Entry := ⟨{2,5,9},{3,6,7},0,1,0⟩

/-- Pair of column key sets obtained from entry 57 in panel 12. -/
abbrev site57 := entry57.toSheet 12

/-- Twenty-five field coefficients for the stationary test of sheet 57. -/
abbrev zero57 : Block :=
  ![0,2,2,10,9,5,7,9,0,9,4,9,2,1,5,8,3,1,4,8,0,10,4,0,5]

theorem read57_0 : recorded site57 0 = zero57 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first57 : stillQuote zero57 1 ≤ entry57.one := by decide +kernel

theorem second57 : stillQuote zero57 2 ≤ entry57.two := by decide +kernel

theorem paid57 : Paid site57 entry57 :=
  regular_price site57 entry57 zero57 read57_0 (by decide) first57 second57

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
