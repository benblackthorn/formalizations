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

/-- First integer coefficient array for the paired witness in case C. -/
abbrev pairedCX : Array11 := literalWords
  ![![-2,0,0,2,-4,2,0,0,0,-2,4],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,-2,2,0,2,-2,2,-4,4,-2,-2],
    ![1,1,-2,1,-1,2,-1,-1,2,0,-2],
    ![-2,-2,1,-1,-1,2,-1,0,2,0,2],
    ![1,-1,2,2,-2,0,-2,0,1,-2,1],
    ![-1,2,-1,-1,2,0,-2,1,1,-2,1],
    ![0,-2,2,-2,2,2,-4,4,-2,2,-2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

/-- Second integer coefficient array for the paired witness in case C. -/
abbrev pairedCY : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![-1,-1,0,-1,3,-4,5,1,-2,-2,2],
    ![0,2,-3,-1,3,-4,1,0,0,0,2],
    ![1,3,-2,0,-2,0,0,0,-1,4,-3],
    ![1,0,1,1,-2,2,2,-1,-5,4,-3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0]]

theorem pairedCPlus0 : posCheck pairedCX pairedCY (-1) (flags 4) 0 := by decide +kernel

theorem pairedCPlus1 : posCheck pairedCX pairedCY (-1) (flags 4) 1 := by decide +kernel

theorem pairedCPlus2 : posCheck pairedCX pairedCY (-1) (flags 4) 2 := by decide +kernel

theorem pairedCPlus3 : posCheck pairedCX pairedCY (-1) (flags 4) 3 := by decide +kernel

theorem pairedCPlus4 : posCheck pairedCX pairedCY (-1) (flags 4) 4 := by decide +kernel

theorem pairedCPlus5 : posCheck pairedCX pairedCY (-1) (flags 4) 5 := by decide +kernel

theorem pairedCPlus6 : posCheck pairedCX pairedCY (-1) (flags 4) 6 := by decide +kernel

theorem pairedCPlus7 : posCheck pairedCX pairedCY (-1) (flags 4) 7 := by decide +kernel

theorem pairedCPlus8 : posCheck pairedCX pairedCY (-1) (flags 4) 8 := by decide +kernel

theorem pairedCPlus9 : posCheck pairedCX pairedCY (-1) (flags 4) 9 := by decide +kernel

theorem pairedCPlus10 : posCheck pairedCX pairedCY (-1) (flags 4) 10 := by decide +kernel

theorem pairedCPlus : ∀ s, posCheck pairedCX pairedCY (-1) (flags 4) s :=
  every_key (posCheck pairedCX pairedCY (-1) (flags 4))
    pairedCPlus0 pairedCPlus1 pairedCPlus2 pairedCPlus3
    pairedCPlus4 pairedCPlus5 pairedCPlus6 pairedCPlus7
    pairedCPlus8 pairedCPlus9 pairedCPlus10

theorem pairedCMinus0 : negCheck pairedCX pairedCY 1 (flags 4) ∅ 0 := by decide +kernel

theorem pairedCMinus1 : negCheck pairedCX pairedCY 1 (flags 4) ∅ 1 := by decide +kernel

theorem pairedCMinus2 : negCheck pairedCX pairedCY 1 (flags 4) ∅ 2 := by decide +kernel

theorem pairedCMinus3 : negCheck pairedCX pairedCY 1 (flags 4) ∅ 3 := by decide +kernel

theorem pairedCMinus4 : negCheck pairedCX pairedCY 1 (flags 4) ∅ 4 := by decide +kernel

theorem pairedCMinus5 : negCheck pairedCX pairedCY 1 (flags 4) ∅ 5 := by decide +kernel

theorem pairedCMinus6 : negCheck pairedCX pairedCY 1 (flags 4) ∅ 6 := by decide +kernel

theorem pairedCMinus7 : negCheck pairedCX pairedCY 1 (flags 4) ∅ 7 := by decide +kernel

theorem pairedCMinus8 : negCheck pairedCX pairedCY 1 (flags 4) ∅ 8 := by decide +kernel

theorem pairedCMinus9 : negCheck pairedCX pairedCY 1 (flags 4) ∅ 9 := by decide +kernel

theorem pairedCMinus10 : negCheck pairedCX pairedCY 1 (flags 4) ∅ 10 := by decide +kernel

theorem pairedCMinus : ∀ s, negCheck pairedCX pairedCY 1 (flags 4) ∅ s :=
  every_key (negCheck pairedCX pairedCY 1 (flags 4) ∅)
    pairedCMinus0 pairedCMinus1 pairedCMinus2 pairedCMinus3
    pairedCMinus4 pairedCMinus5 pairedCMinus6 pairedCMinus7
    pairedCMinus8 pairedCMinus9 pairedCMinus10

theorem pairedCProof : Witness pairedCX pairedCY wide (cloud 0) 1 (-1) (flags 4) ∅ := by
  refine witnessed ?_ ?_ ?_ ?_ pairedCPlus pairedCMinus <;> decide +kernel

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
