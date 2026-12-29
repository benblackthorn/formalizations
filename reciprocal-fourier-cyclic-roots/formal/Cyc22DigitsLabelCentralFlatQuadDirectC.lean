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

/-- First integer coefficient array for the direct witness in case C. -/
abbrev directCX : Array11 := literalWords
  ![![-2,-2,-2,2,2,0,4,-4,2,-2,2],
    ![-3,0,3,-2,-1,2,-1,-2,1,2,1],
    ![2,5,-5,-2,4,2,-5,1,2,1,-5],
    ![4,-2,-4,8,-4,2,-4,4,-2,-2,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,-4,4,-2,-2,0,4,-2,-4,8,-4],
    ![1,2,1,-5,2,5,-5,-2,4,2,-5],
    ![2,1,-3,0,3,-2,-1,2,-1,-2,1]]

/-- Second integer coefficient array for the direct witness in case C. -/
abbrev directCY : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-5,0,-1,6,-7,0,3,2,-1,-2,5],
    ![-4,5,1,-2,-2,2,-1,-1,0,-1,3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![1,0,1,-3,4,-5,-1,2,2,-2,1],
    ![2,-5,5,0,1,-6,7,0,-3,-2,1]]

theorem directCPlus0 : posCheck directCX directCY 1 (flags 4) 0 := by decide +kernel

theorem directCPlus1 : posCheck directCX directCY 1 (flags 4) 1 := by decide +kernel

theorem directCPlus2 : posCheck directCX directCY 1 (flags 4) 2 := by decide +kernel

theorem directCPlus3 : posCheck directCX directCY 1 (flags 4) 3 := by decide +kernel

theorem directCPlus4 : posCheck directCX directCY 1 (flags 4) 4 := by decide +kernel

theorem directCPlus5 : posCheck directCX directCY 1 (flags 4) 5 := by decide +kernel

theorem directCPlus6 : posCheck directCX directCY 1 (flags 4) 6 := by decide +kernel

theorem directCPlus7 : posCheck directCX directCY 1 (flags 4) 7 := by decide +kernel

theorem directCPlus8 : posCheck directCX directCY 1 (flags 4) 8 := by decide +kernel

theorem directCPlus9 : posCheck directCX directCY 1 (flags 4) 9 := by decide +kernel

theorem directCPlus10 : posCheck directCX directCY 1 (flags 4) 10 := by decide +kernel

theorem directCPlus : ∀ s, posCheck directCX directCY 1 (flags 4) s :=
  every_key (posCheck directCX directCY 1 (flags 4))
    directCPlus0 directCPlus1 directCPlus2 directCPlus3
    directCPlus4 directCPlus5 directCPlus6 directCPlus7
    directCPlus8 directCPlus9 directCPlus10

theorem directCMinus0 : negCheck directCX directCY (-1) (flags 4) {3} 0 := by decide +kernel

theorem directCMinus1 : negCheck directCX directCY (-1) (flags 4) {3} 1 := by decide +kernel

theorem directCMinus2 : negCheck directCX directCY (-1) (flags 4) {3} 2 := by decide +kernel

theorem directCMinus3 : negCheck directCX directCY (-1) (flags 4) {3} 3 := by decide +kernel

theorem directCMinus4 : negCheck directCX directCY (-1) (flags 4) {3} 4 := by decide +kernel

theorem directCMinus5 : negCheck directCX directCY (-1) (flags 4) {3} 5 := by decide +kernel

theorem directCMinus6 : negCheck directCX directCY (-1) (flags 4) {3} 6 := by decide +kernel

theorem directCMinus7 : negCheck directCX directCY (-1) (flags 4) {3} 7 := by decide +kernel

theorem directCMinus8 : negCheck directCX directCY (-1) (flags 4) {3} 8 := by decide +kernel

theorem directCMinus9 : negCheck directCX directCY (-1) (flags 4) {3} 9 := by decide +kernel

theorem directCMinus10 : negCheck directCX directCY (-1) (flags 4) {3} 10 := by decide +kernel

theorem directCMinus : ∀ s, negCheck directCX directCY (-1) (flags 4) {3} s :=
  every_key (negCheck directCX directCY (-1) (flags 4) {3})
    directCMinus0 directCMinus1 directCMinus2 directCMinus3
    directCMinus4 directCMinus5 directCMinus6 directCMinus7
    directCMinus8 directCMinus9 directCMinus10

theorem directCProof : Witness directCX directCY (cloud 0) wide (-1) 1 (flags 4) {3} := by
  refine witnessed ?_ ?_ ?_ ?_ directCPlus directCMinus <;> decide +kernel

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
