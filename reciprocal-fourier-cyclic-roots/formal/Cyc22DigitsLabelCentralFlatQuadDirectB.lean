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

/-- First integer coefficient array for the direct witness in case B. -/
abbrev directBX : Array11 := literalWords
  ![![2,0,2,2,-4,4,-6,0,0,0,0],
    ![-1,2,-2,-1,4,-2,-2,4,-1,-1,0],
    ![3,-5,0,5,-2,-5,6,-1,-2,0,1],
    ![0,-6,10,-8,0,2,0,-2,2,0,2],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![2,0,-2,2,0,2,0,-6,10,-8,0],
    ![-1,-2,0,1,3,-5,0,5,-2,-5,6],
    ![-1,0,-1,2,-2,-1,4,-2,-2,4,-1]]

/-- Second integer coefficient array for the direct witness in case B. -/
abbrev directBY : Array11 := literalWords
  ![![0,0,0,0,0,0,0,0,0,0,0],
    ![-3,0,-4,5,-2,-4,4,0,1,-3,6],
    ![-1,-1,4,1,-4,3,0,-5,4,-4,3],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0],
    ![5,-4,4,-3,1,1,-4,-1,4,-3,0],
    ![3,-6,3,0,4,-5,2,4,-4,0,-1]]

theorem directBPlus0 : posCheck directBX directBY 1 (flags 3) 0 := by decide +kernel

theorem directBPlus1 : posCheck directBX directBY 1 (flags 3) 1 := by decide +kernel

theorem directBPlus2 : posCheck directBX directBY 1 (flags 3) 2 := by decide +kernel

theorem directBPlus3 : posCheck directBX directBY 1 (flags 3) 3 := by decide +kernel

theorem directBPlus4 : posCheck directBX directBY 1 (flags 3) 4 := by decide +kernel

theorem directBPlus5 : posCheck directBX directBY 1 (flags 3) 5 := by decide +kernel

theorem directBPlus6 : posCheck directBX directBY 1 (flags 3) 6 := by decide +kernel

theorem directBPlus7 : posCheck directBX directBY 1 (flags 3) 7 := by decide +kernel

theorem directBPlus8 : posCheck directBX directBY 1 (flags 3) 8 := by decide +kernel

theorem directBPlus9 : posCheck directBX directBY 1 (flags 3) 9 := by decide +kernel

theorem directBPlus10 : posCheck directBX directBY 1 (flags 3) 10 := by decide +kernel

theorem directBPlus : ∀ s, posCheck directBX directBY 1 (flags 3) s :=
  every_key (posCheck directBX directBY 1 (flags 3))
    directBPlus0 directBPlus1 directBPlus2 directBPlus3
    directBPlus4 directBPlus5 directBPlus6 directBPlus7
    directBPlus8 directBPlus9 directBPlus10

theorem directBMinus0 : negCheck directBX directBY (-1) (flags 3) {3} 0 := by decide +kernel

theorem directBMinus1 : negCheck directBX directBY (-1) (flags 3) {3} 1 := by decide +kernel

theorem directBMinus2 : negCheck directBX directBY (-1) (flags 3) {3} 2 := by decide +kernel

theorem directBMinus3 : negCheck directBX directBY (-1) (flags 3) {3} 3 := by decide +kernel

theorem directBMinus4 : negCheck directBX directBY (-1) (flags 3) {3} 4 := by decide +kernel

theorem directBMinus5 : negCheck directBX directBY (-1) (flags 3) {3} 5 := by decide +kernel

theorem directBMinus6 : negCheck directBX directBY (-1) (flags 3) {3} 6 := by decide +kernel

theorem directBMinus7 : negCheck directBX directBY (-1) (flags 3) {3} 7 := by decide +kernel

theorem directBMinus8 : negCheck directBX directBY (-1) (flags 3) {3} 8 := by decide +kernel

theorem directBMinus9 : negCheck directBX directBY (-1) (flags 3) {3} 9 := by decide +kernel

theorem directBMinus10 : negCheck directBX directBY (-1) (flags 3) {3} 10 := by decide +kernel

theorem directBMinus : ∀ s, negCheck directBX directBY (-1) (flags 3) {3} s :=
  every_key (negCheck directBX directBY (-1) (flags 3) {3})
    directBMinus0 directBMinus1 directBMinus2 directBMinus3
    directBMinus4 directBMinus5 directBMinus6 directBMinus7
    directBMinus8 directBMinus9 directBMinus10

theorem directBProof : Witness directBX directBY (cloud 0) wide (-1) 1 (flags 3) {3} := by
  refine witnessed ?_ ?_ ?_ ?_ directBPlus directBMinus <;> decide +kernel

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
