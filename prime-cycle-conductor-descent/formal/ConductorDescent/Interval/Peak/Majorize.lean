module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# A quadratic form bounded by absolute row sums
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

namespace Full

open Matrix
open scoped Matrix ComplexOrder

variable {I : Type u} [Fintype I]

private theorem term (x y d : ℂ) :
    2 * (star x * (d*y)).re ≤ ‖d‖*‖x‖^2 + ‖d‖*‖y‖^2 := by
  have b := Complex.re_le_norm (star x * (d*y))
  rw [norm_mul,norm_star,norm_mul] at b
  nlinarith [mul_nonneg (norm_nonneg d) (sq_nonneg (‖x‖ - ‖y‖))]

theorem abs_bound (R : Matrix I I ℂ) (z : I → ℂ)
    (sym : ∀ i j, ‖R i j - 1‖ = ‖R j i - 1‖) (zero : ∑ i, z i = 0) :
    (star z ⬝ᵥ R *ᵥ z).re ≤ ∑ i, (∑ j, ‖R i j - 1‖) * ‖z i‖^2 := by
  have eq (i : I) : (R *ᵥ z) i = ∑ j, (R i j - 1) * z j := by
    simp only [mulVec,dotProduct,sub_mul,one_mul,sum_sub_distrib,zero,sub_zero]
  have swap : ∑ i, ∑ j, ‖R i j - 1‖ * ‖z j‖^2 =
      ∑ i, ∑ j, ‖R i j - 1‖ * ‖z i‖^2 := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [sym]))
  have b := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => term (z i) (z j) (R i j - 1)))
  simp only [sum_add_distrib,← mul_sum,swap] at b
  simp only [dotProduct,Pi.star_apply,eq,mul_sum,Complex.re_sum,sum_mul]
  linarith

end Full

end ConductorDescent.Interval.Peak
