module

public import Cyc22PaleyTripleImpossible
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (BelowDegree)

/-- These are the ten powers 0,…,9 at the eleven scalar field points. -/
theorem low_field_sum (m : ℕ) (hm : m < 10) : unsignedPower Finset.univ m = 0 :=
  (show ∀ j : Fin 10, unsignedPower Finset.univ j.val = 0 by decide) ⟨m,hm⟩

theorem gap_kernel_sum (h k r : F) (j : ℕ) (hj : j ≤ 6) :
    (∑ i : F, gapKernel h k r i * i^j) = 0 := by
  rw [gap_power_sum,low_field_sum (j+3) (by omega),low_field_sum (j+2) (by omega),
    low_field_sum (j+1) (by omega),low_field_sum j (by omega)]
  ring

/-- The top degree is 4+3+2=9. All three moments use exactly
the same quartic and the same three missing sites. -/
theorem quartic_total {A : Polynomial F} (ha : BelowDegree A 5)
    (h k r : F) (j : ℕ) (hj : j ≤ 2) :
    (∑ i : F, A.eval i * (gapKernel h k r i * i^j)) = 0 := by
  have ht : A.natDegree < 5 := by
    rcases ha with ha|ha
    · rw [ha,Polynomial.natDegree_zero]; decide
    · exact ha
  simp only [Polynomial.eval_eq_sum_range' ht,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm' := Finset.mem_range.mp hm
  have he (i : F) : A.coeff m * i^m * (gapKernel h k r i * i^j) =
      A.coeff m * (gapKernel h k r i * i^(m+j)) := by
    rw [pow_add]
    ring
  simp only [he,← Finset.mul_sum,gap_kernel_sum h k r (m+j) (by omega),mul_zero]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
