module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

public section

namespace RF.CyclicRootRoles.At22.Phi11Support

open Polynomial
open scoped BigOperators

/-- Integer coefficient vector for exponents zero through nine. -/
abbrev Reduced := Fin 10 → ℤ

/-- Polynomial with the ten reduced coefficients in ascending order. -/
@[expose] noncomputable def toPoly (c : Reduced) : ℤ[X] :=
  ∑ i : Fin 10, monomial i.val (c i)

theorem coeff_at (c : Reduced) (i : Fin 10) :
    (toPoly c).coeff i.val = c i := by
  rw [toPoly, finsetSum_coeff, Finset.sum_eq_single i]
  · exact coeff_monomial_same _ _
  · intro j _ hji
    have hne : j.val ≠ i.val := fun e => hji (Fin.ext e)
    simp [Ne.symm hne]
  · simp

theorem degree_bound (c : Reduced) : (toPoly c).natDegree ≤ 9 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [toPoly, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hi : i.val < n := lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt hn)
  simp [ne_of_gt hi]

theorem vector_zero (c : Reduced) : toPoly c = 0 ↔ c = 0 := by
  constructor
  · intro h
    funext i
    simpa only [h, coeff_zero, Pi.zero_apply] using (coeff_at c i).symm
  · rintro rfl
    simp [toPoly]

end RF.CyclicRootRoles.At22.Phi11Support
