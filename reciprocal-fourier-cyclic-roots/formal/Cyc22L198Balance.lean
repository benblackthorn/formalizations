module

public import Cyc22L198Linear

public section

/- Balancing recovers the omitted equation. The atlas variable d is
   the weighted reciprocal w·y, not the bare inverse y. -/
namespace RF.CyclicRootRoles.At22.CompareAtlas
open scoped BigOperators Classical
noncomputable section
variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Multiply a reciprocal coordinate by its scalar weight in the target algebra. -/
@[expose] def weightBy (w : Weight) (y : Mark → R) (m : Mark) : R :=
  algebraMap ℂ R (w m) * y m

/-- Remove the scalar weight from a dependence coefficient using its inverse. -/
@[expose] def unweight (w : Weight) (d : Mark → R) (m : Mark) : R :=
  algebraMap ℂ R ((w m)⁻¹) * d m

theorem cancel_weight (w : Weight) (nz : ∀ m, w m ≠ 0) (d : Mark → R) (m : Mark) :
    weightBy w (unweight w d) m = d m := by
  rw [weightBy, unweight, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (nz m), map_one, one_mul]

theorem cancel_inverse (w : Weight) (nz : ∀ m, w m ≠ 0) (y : Mark → R) (m : Mark) :
    unweight w (weightBy w y) m = y m := by
  rw [unweight, weightBy, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (nz m), map_one, one_mul]

theorem weighted_product (w : Weight) (x : G → R) (y : Mark → R)
    (hy : ∀ m, value x m * y m = 1) (m : Mark) :
    value x m * weightBy w y m = algebraMap ℂ R (w m) := by
  rw [weightBy, mul_left_comm, hy, mul_one]

theorem inverse_product (w : Weight) (nz : ∀ m, w m ≠ 0) (u d : Mark → R)
    (prod : ∀ m, u m * d m = algebraMap ℂ R (w m)) (m : Mark) :
    u m * unweight w d m = 1 := by
  rw [unweight, mul_left_comm, prod, ← map_mul, inv_mul_cancel₀ (nz m), map_one]

theorem contract (x : G → R) (d : Mark → R) :
    (∑ i : G, x i * gradient d i) = ∑ m : Mark, value x m * d m := by
  simp only [gradient, value, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, mul_assoc]

theorem complete (w : Weight) (total : balanced w) (x : G → R) (d : Mark → R)
    (zero : x 0 = 1) (prod : ∀ m, value x m * d m = algebraMap ℂ R (w m))
    (partialRows : ∀ i : G, i ≠ 0 → gradient d i = 0) :
    ∀ i : G, gradient d i = 0 := by
  have t : (∑ i : G, x i * gradient d i) = 0 := by
    rw [contract]
    simp only [prod]
    rw [← map_sum, show (∑ m : Mark, w m) = 0 from total, map_zero]
  intro i
  by_cases hi : i = 0
  · subst i
    rw [Finset.sum_eq_single 0] at t
    · simpa only [zero, one_mul] using t
    · intro j _ hj
      rw [partialRows j hj, mul_zero]
    · simp
  exact partialRows i hi

end
end RF.CyclicRootRoles.At22.CompareAtlas
