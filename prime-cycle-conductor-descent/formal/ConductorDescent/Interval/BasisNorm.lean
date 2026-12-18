module

public import ConductorDescent.Interval.BasisWeights

/-!
# A squared norm bound for the comparison rows

For an integral vector of weight at most four with each absolute entry
at most three, the squared norm is at most ten. Unused coordinates of
the frame cost only one.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]

/-- Squared Euclidean norm. -/
@[expose]
def sizeSq (r : Row I) := ∑ i, (r i) ^ 2

omit [DecidableEq I] in
theorem nonnegative (r : Row I) : 0 ≤ sizeSq r :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem unit_size (i : I) : sizeSq ((1 : Matrix I I ℤ) i) = 1 := by
  simp [sizeSq, Matrix.one_apply, ite_pow]

theorem short_size (r : Row I) (small : weight r ≤ 4) (bound : ∀ i, (r i).natAbs ≤ 3) :
    sizeSq r ≤ 10 := by
  have sum : (∑ i, ((r i).natAbs : ℤ)) ≤ 4 := by unfold weight at small; exact_mod_cast small
  have estimate (i : I) (h : (r i).natAbs ≤ 2) : (r i)^2 ≤ 2 * ((r i).natAbs : ℤ) := by
    rw [← Int.natAbs_sq]
    have : ((r i).natAbs : ℤ) ≤ 2 := by exact_mod_cast h
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right this (Int.natCast_nonneg _)
  by_cases all : ∀ i, (r i).natAbs ≤ 2
  · have h := sum_le_sum (s := univ) (fun i _ => estimate i (all i))
    rw [← mul_sum] at h
    unfold sizeSq
    omega
  push Not at all
  obtain ⟨i, hi⟩ := all
  have eq : (r i).natAbs = 3 := by have := bound i; omega
  have ex (j) (ne : j ≠ i) : (r j)^2 ≤ ((r j).natAbs : ℤ) := by
    have h : (r i).natAbs + (r j).natAbs ≤ weight r := by
      simpa [ne.symm, weight] using sum_le_sum_of_subset (f := fun z => (r z).natAbs)
        (subset_univ ({i, j} : Finset I))
    rw [← Int.natAbs_sq]
    rcases show (r j).natAbs = 0 ∨ (r j).natAbs = 1 by omega with h | h <;> simp [h]
  have rest := sum_le_sum (s := univ.erase i) (fun j hj => ex j (mem_erase.mp hj).1)
  rw [← sum_erase_add _ _ (mem_univ i), eq] at sum
  unfold sizeSq
  rw [← sum_erase_add _ _ (mem_univ i), ← Int.natAbs_sq (r i), eq]
  omega

end ConductorDescent.Interval.Basis
