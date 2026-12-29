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

/-- Frequency input 32: N=1A, P=268, R=035, H=479. A denotes ten. -/
abbrev entry32 : Entry := ⟨{0,3,5},{4,7,9},1,0,0⟩

/-- Pair of column key sets obtained from entry 32 in panel 10. -/
abbrev site32 := entry32.toSheet 10

/-- Twenty-five field coefficients for the stationary test of sheet 32. -/
abbrev zero32 : Block :=
  ![0,6,4,10,4,1,2,4,2,10,9,9,8,10,0,5,5,4,4,6,9,6,3,5,4]

theorem read32_0 : recorded site32 0 = zero32 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first32 : stillQuote zero32 1 ≤ entry32.one := by decide +kernel

theorem second32 : stillQuote zero32 2 ≤ entry32.two := by decide +kernel

theorem paid32 : Paid site32 entry32 :=
  regular_price site32 entry32 zero32 read32_0 (by decide) first32 second32

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
