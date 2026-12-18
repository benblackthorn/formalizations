module

public import ConductorDescent.Interval.Peak.Product
import ConductorDescent.Interval.Peak.Estimate
import Mathlib.Tactic.Linarith

/-!
# Cancellation at the double and at a sum of frequencies
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

namespace Full

namespace Dual

variable {A : Type u} [AddCommGroup A] [Fintype A]

variable {n : ℝ}

omit [AddCommGroup A] in
private theorem half (np : 0 < n) {g : A → ℂ} (zero : ∑ i, g i = 0)
    (bound : n * ∑ i, ‖g i‖ ≤ 16) (s : Finset A) : n * ‖∑ i ∈ s, g i‖ ≤ 8 := by
  have eq : ∑ i ∈ s, g i = -∑ i ∈ sᶜ, g i :=
    eq_neg_of_add_eq_zero_left ((sum_add_sum_compl s g).trans zero)
  have b : ‖∑ i ∈ s, g i‖ + ‖∑ i ∈ s, g i‖ ≤ ∑ i, ‖g i‖ := by
    rw [← sum_add_sum_compl s]
    apply add_le_add (norm_sum_le _ _)
    rw [eq,norm_neg]
    exact norm_sum_le _ _
  linarith only [mul_le_mul_of_nonneg_left b np.le,bound]

theorem impossible (lo : 43 ≤ n) (h : A → ℂ)
    (energy : ∑ i, ‖h i‖ ^ 2 = 1) (mass : ∑ i, ‖h i‖ ≤ 3)
    (zero : n * ‖h 0‖ = 1) (neg : ∀ i, ‖h (-i)‖ = ‖h i‖)
    (odd : ∀ i : A, i ≠ 0 → i+i ≠ 0)
    (vanish : ∀ k : A, k ≠ 0 → ∑ i, h i * h (k-i) = 0)
    (pairs : ∀ k : A, k ≠ 0 → n * ∑ i, ‖h i * h (k-i)‖ ≤ 16) : False := by
  classical
  have np : 0 < n := by linarith
  obtain ⟨j,_,max⟩ := Finset.exists_max_image univ (fun i => ‖h i‖) univ_nonempty
  have low : 1 ≤ 3 * ‖h j‖ := by
    rw [← energy]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right mass (norm_nonneg _))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_left (max i hi) (norm_nonneg _)
  have nz : j ≠ 0 := by
    rintro rfl
    nlinarith [norm_nonneg (h 0)]
  have dd := odd j nz
  have top : n * ‖h j‖ ^ 2 ≤ 8 := by
    have e := half np (vanish _ dd) (pairs _ dd) {j}
    rw [sum_singleton,add_sub_cancel_left,norm_mul,← sq] at e
    exact e
  have diff : j ≠ -j := fun eq => dd (eq_neg_iff_add_eq_zero.mp eq)
  let S : Finset A := {j,-j}
  have other : ∑ i ∈ Sᶜ, n * ‖h j‖ * ‖h i‖ ^ 2 ≤ ∑ i ∈ Sᶜ, 4 * ‖h i‖ := by
    apply sum_le_sum
    intro i hi
    simp only [S,mem_compl,mem_insert,mem_singleton,not_or] at hi
    have ne : j+i ≠ 0 := fun eq => hi.2 (eq_neg_of_add_eq_zero_right eq)
    have e := half np (vanish _ ne) (pairs _ ne) {j,i}
    rw [sum_pair (Ne.symm hi.1),add_sub_cancel_left,add_sub_cancel_right,
      mul_comm (h i),← two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),
      norm_mul] at e
    rw [sq,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith
  rw [← sum_add_sum_compl S] at energy mass
  rw [← mul_sum,← mul_sum] at other
  simp only [S,sum_pair diff,neg] at energy mass
  apply no_spectrum lo low top
  unfold S at other
  nlinarith only [other,mass,congrArg (fun x => n * ‖h j‖ * x) energy]

end Dual

end Full

end ConductorDescent.Interval.Peak
