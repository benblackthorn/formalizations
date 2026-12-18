module

public import ConductorDescent.NineMotion.Middle.Orientation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bounds from a single row

The score of either row consumes part of the nonnegative
total in each direction. Pairing a direction with its negative
also gives a bound before the second mask has been chosen.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Pairs

open Triples Finset ThinProducts

/-- Pair the profile with the kernel dilated by d. -/
@[expose] def energy (f : Weights) (d : Site) : ℤ :=
  ∑ t, f t * kernel (d*t)

/-- Directed difference counts of A against itself. -/
@[expose] def alone (A : Mask) : Weights := fun t => differenceCount A A t

/-- Five times the dilated catalogue profile plus the combined mask size. -/
@[expose] def pooled (r : ℕ) (d : Site) : Weights :=
  fun t => 5 * rotate (Catalogue.model r) d t + Catalogue.mass r

variable {i r : ℕ} {d j : Site} {T U V : Mask}

theorem score_range (A B : Mask) (t : Site) :
    0 ≤ score A B t ∧ score A B t ≤ 2*(A.card : ℤ) + B.card := by
  have h (X Y : Mask) : differenceCount X Y t ≤ X.card := by
    rw [column_count]
    exact card_filter_le _ _
  unfold score
  have := h A B
  have := h A A
  have := h B B
  omega

theorem energy_bound {f : Weights} (hf : ∀ t, 0 ≤ f t) (d : Site) :
    energy f d ≤ 2048 * ∑ t, f t := by
  rw [energy,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (bound_kernel _).2 (hf i)

theorem score_bound (A B : Mask) (d : Site) :
    energy (score A B) d ≤ 2048 *
      ((A.card : ℤ)^2 + B.card^2 + (A.card : ℤ) * B.card) := by
  rw [← score_total]
  exact energy_bound (fun t => (score_range A B t).1) d

private theorem opposite (A B : Mask) (j : Site) :
    energy (score B A) j = energy (score A B) (-j) := by
  have h (X Y : Mask) :
      (∑ t, (differenceCount X Y t : ℤ) * kernel (-j*t)) =
      (∑ t, (differenceCount Y X t : ℤ) * kernel (j*t)) := by
    rw [differences,differences,sum_comm]
    simp only [neg_mul,← mul_neg,neg_sub]
  simp only [energy,score,add_mul,sum_add_distrib,h]
  ac_rfl

theorem first_bound (A B : Mask) (hj : j ≠ 0) :
    3 * energy (alone A) j ≤
      2 * (energy (score A B) j + energy (score A B) (-j)) := by
  rw [← opposite]
  simp only [energy,alone,← change_test hj]
  exact test_single _ _ _ _

namespace Match

variable (h : Match i r d T U V)
include h

theorem time (t : Site) :
    pooled r d t = score (seed i) T t + score U V t + 15 := by
  have := h.value t
  unfold pooled
  omega

theorem split_energy (hj : j ≠ 0) :
    energy (pooled r d) j = energy (score (seed i) T) j + energy (score U V) j := by
  simp only [energy,h.time,add_mul,sum_add_distrib,← mul_sum,change hj kernel,kernel_zero,
    mul_zero,add_zero]

theorem projected (hj : j ≠ 0) :
    energy (score (seed i) T) j ≤ energy (pooled r d) j := by
  rw [h.split_energy hj]
  exact le_add_of_nonneg_right (row_test hj _ _)

theorem initial (hj : j ≠ 0) :
    3 * energy (alone (seed i)) j ≤
    2 * (energy (pooled r d) j + energy (pooled r d) (-j)) := by
  have := h.projected hj
  have := h.projected (neg_ne_zero.mpr hj)
  have := first_bound (seed i) T hj
  omega

end Match

end ConductorDescent.NineMotion.Middle.Pairs
