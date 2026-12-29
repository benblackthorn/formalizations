module

public import Cyc22DigitsLabelCentralFlatQuadWitnessBits

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

/-- First integer coefficient array for the paired witness in case B. -/
abbrev pairedBX : Array11 := literalWords
  ![![2,4,-4,-2,6,-8,4,0,-4,8,-6],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![4,-2,2,0,-2,2,-4,0,2,-2,0],
    ![-2,3,-2,0,1,-1,3,-2,-1,4,-3],
    ![-2,0,4,-1,0,1,-2,1,-2,-1,2],
    ![1,-4,0,2,-2,1,2,-1,2,-1,0],
    ![0,2,-3,2,3,-4,1,2,-3,1,-1],
    ![0,-2,2,-4,0,2,-2,0,4,-2,2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Second integer coefficient array for the paired witness in case B. -/
abbrev pairedBY : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,-5,4,-4,3,-1,-1,4,1,-4,3],
    ![4,4,-6,5,0,-5,4,-5,0,5,-6],
    ![-5,6,-4,-4,6,-5,0,5,-4,5,0],
    ![4,-4,5,0,-3,4,-1,-4,1,1,-3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem pairedBPlus0 : posCheck pairedBX pairedBY (-1) (flags 3) 0 := by decide +kernel

theorem pairedBPlus1 : posCheck pairedBX pairedBY (-1) (flags 3) 1 := by decide +kernel

theorem pairedBPlus2 : posCheck pairedBX pairedBY (-1) (flags 3) 2 := by decide +kernel

theorem pairedBPlus3 : posCheck pairedBX pairedBY (-1) (flags 3) 3 := by decide +kernel

theorem pairedBPlus4 : posCheck pairedBX pairedBY (-1) (flags 3) 4 := by decide +kernel

theorem pairedBPlus5 : posCheck pairedBX pairedBY (-1) (flags 3) 5 := by decide +kernel

theorem pairedBPlus6 : posCheck pairedBX pairedBY (-1) (flags 3) 6 := by decide +kernel

theorem pairedBPlus7 : posCheck pairedBX pairedBY (-1) (flags 3) 7 := by decide +kernel

theorem pairedBPlus8 : posCheck pairedBX pairedBY (-1) (flags 3) 8 := by decide +kernel

theorem pairedBPlus9 : posCheck pairedBX pairedBY (-1) (flags 3) 9 := by decide +kernel

theorem pairedBPlus10 : posCheck pairedBX pairedBY (-1) (flags 3) 10 := by decide +kernel

theorem pairedBPlus : ∀ s, posCheck pairedBX pairedBY (-1) (flags 3) s :=
  every_key (posCheck pairedBX pairedBY (-1) (flags 3))
    pairedBPlus0 pairedBPlus1 pairedBPlus2 pairedBPlus3
    pairedBPlus4 pairedBPlus5 pairedBPlus6 pairedBPlus7
    pairedBPlus8 pairedBPlus9 pairedBPlus10

theorem pairedBMinus0 : negCheck pairedBX pairedBY 1 (flags 3) ∅ 0 := by decide +kernel

theorem pairedBMinus1 : negCheck pairedBX pairedBY 1 (flags 3) ∅ 1 := by decide +kernel

theorem pairedBMinus2 : negCheck pairedBX pairedBY 1 (flags 3) ∅ 2 := by decide +kernel

theorem pairedBMinus3 : negCheck pairedBX pairedBY 1 (flags 3) ∅ 3 := by decide +kernel

theorem pairedBMinus4 : negCheck pairedBX pairedBY 1 (flags 3) ∅ 4 := by decide +kernel

theorem pairedBMinus5 : negCheck pairedBX pairedBY 1 (flags 3) ∅ 5 := by decide +kernel

theorem pairedBMinus6 : negCheck pairedBX pairedBY 1 (flags 3) ∅ 6 := by decide +kernel

theorem pairedBMinus7 : negCheck pairedBX pairedBY 1 (flags 3) ∅ 7 := by decide +kernel

theorem pairedBMinus8 : negCheck pairedBX pairedBY 1 (flags 3) ∅ 8 := by decide +kernel

theorem pairedBMinus9 : negCheck pairedBX pairedBY 1 (flags 3) ∅ 9 := by decide +kernel

theorem pairedBMinus10 : negCheck pairedBX pairedBY 1 (flags 3) ∅ 10 := by decide +kernel

theorem pairedBMinus : ∀ s, negCheck pairedBX pairedBY 1 (flags 3) ∅ s :=
  every_key (negCheck pairedBX pairedBY 1 (flags 3) ∅)
    pairedBMinus0 pairedBMinus1 pairedBMinus2 pairedBMinus3
    pairedBMinus4 pairedBMinus5 pairedBMinus6 pairedBMinus7
    pairedBMinus8 pairedBMinus9 pairedBMinus10

theorem pairedBProof : Witness pairedBX pairedBY wide (cloud 0) 1 (-1) (flags 3) ∅ := by
  refine witnessed ?_ ?_ ?_ ?_ pairedBPlus pairedBMinus <;> decide +kernel

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
