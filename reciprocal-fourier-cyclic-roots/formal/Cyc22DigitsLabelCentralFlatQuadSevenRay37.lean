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

/-- Frequency input 37: N=1A, P=268, R=049, H=357. A denotes ten. -/
abbrev entry37 : Entry := ⟨{0,4,9},{3,5,7},0,0,0⟩

/-- Pair of column key sets obtained from entry 37 in panel 10. -/
abbrev site37 := entry37.toSheet 10

/-- Twenty-five field coefficients for the stationary test of sheet 37. -/
abbrev zero37 : Block :=
  ![0,7,3,3,2,3,7,10,10,7,2,1,6,3,6,4,4,6,10,7,10,3,2,10,4]

theorem read37_0 : recorded site37 0 = zero37 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first37 : stillQuote zero37 1 ≤ entry37.one := by decide +kernel

theorem second37 : stillQuote zero37 2 ≤ entry37.two := by decide +kernel

theorem paid37 : Paid site37 entry37 :=
  regular_price site37 entry37 zero37 read37_0 (by decide) first37 second37

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
