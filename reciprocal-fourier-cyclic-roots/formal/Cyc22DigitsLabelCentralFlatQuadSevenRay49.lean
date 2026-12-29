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

/-- Frequency input 49: N=1A, P=578, R=049, H=236. A denotes ten. -/
abbrev entry49 : Entry := ⟨{0,4,9},{2,3,6},0,0,0⟩

/-- Pair of column key sets obtained from entry 49 in panel 11. -/
abbrev site49 := entry49.toSheet 11

/-- Twenty-five field coefficients for the stationary test of sheet 49. -/
abbrev zero49 : Block :=
  ![0,1,0,2,2,10,2,3,8,1,0,5,8,2,1,8,9,10,8,0,8,2,1,0,2]

theorem read49_0 : recorded site49 0 = zero49 := by
  funext i
  fin_cases i <;> decide +kernel

theorem first49 : stillQuote zero49 1 ≤ entry49.one := by decide +kernel

theorem second49 : stillQuote zero49 2 ≤ entry49.two := by decide +kernel

theorem paid49 : Paid site49 entry49 :=
  regular_price site49 entry49 zero49 read49_0 (by decide) first49 second49

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
