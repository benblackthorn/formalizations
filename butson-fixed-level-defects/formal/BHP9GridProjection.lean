module

public import BHT1StrictPeak
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/- gram v w is linear in v. Orthogonal projection uses z, not conj z.
   In particular the comparison is also valid at tr = 0. -/
noncomputable section
namespace BHP9.Packing
open scoped ComplexConjugate
open Butson.TensorScale (traceValue)
open Butson.TensorScale.Index (gram cells gram_cells deviation)

variable {J : Type} [Fintype J]

/-- Squared Euclidean distance between two complex coordinate vectors. -/
@[expose] def cost (v w : J → ℂ) : ℝ := ∑ i, ‖v i - w i‖^2

theorem cost_nonneg (v w : J → ℂ) : 0 ≤ cost v w :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem cost_triangle (v w u : J → ℂ) :
    cost v w ≤ 2 * (cost v u + cost w u) := by
  unfold cost
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have eq : v i - w i = (v i - u i) + (u i - w i) := by ring
  have le : ‖v i - w i‖ ≤ ‖v i - u i‖ + ‖w i - u i‖ := by
    rw [eq, norm_sub_rev (w i) (u i)]
    exact norm_add_le _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) le 2).trans ?_
  nlinarith only [sq_nonneg (‖v i - u i‖ - ‖w i - u i‖)]

private theorem right_scale (v w : J → ℂ) (z : ℂ) :
    gram v (fun i => z * w i) = conj z * gram v w := by
  unfold gram
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul]
  ring

private theorem both_scale (w : J → ℂ) (z : ℂ) :
    gram (fun i => z * w i) (fun i => z * w i) = z * conj z * gram w w := by
  unfold gram
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul]
  ring

theorem projected {x y : J → ℂ} {z : ℂ}
    (hx : gram x x = 36) (hy : gram y y = 36) (hxy : gram y x = 36*z) :
    cost y (fun i => z * x i) = 36*(1 - ‖z‖^2) := by
  have h : z * conj z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have u : conj z * (36*z) = z * conj z * 36 := by ring
  unfold cost
  rw [deviation, both_scale, right_scale, hx, hy, hxy, u, h]
  norm_num [Complex.mul_re, ← Complex.ofReal_pow]
  ring

variable [DecidableEq J] {G : Type} [Group G]
    (A : G →* Matrix J J ℂ) (unit : ∀ g, A g ∈ unitary (Matrix J J ℂ))

include unit in
theorem self_gram (card : Fintype.card J = 36) (g : G) :
    gram (cells (A g)) (cells (A g)) = 36 := by
  rw [gram_cells, Unitary.star_mul_self_of_mem (unit g), Matrix.trace_one, card]
  norm_num

include unit in
theorem cross_gram (card : Fintype.card J = 36) (x y : G) :
    gram (cells (A y)) (cells (A x)) = 36 * traceValue A (x⁻¹ * y) := by
  have e : star (A x) = A (x⁻¹) := by
    calc
      _ = star (A x) * (A x * A (x⁻¹)) := by
        rw [← map_mul A x (x⁻¹), mul_inv_cancel, map_one, mul_one]
      _ = _ := by rw [← mul_assoc, Unitary.star_mul_self_of_mem (unit x), one_mul]
  unfold traceValue
  rw [gram_cells, e, map_mul, card]
  norm_num
  ring

end BHP9.Packing
end
