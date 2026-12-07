-- Modified for the Hadamard counting supplement. See PROVENANCE.md for the edits.
-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

namespace Commons.Analysis.Measure

open MeasureTheory

/-- For `ε > 0`, `x : EuclideanSpace ℝ (Fin n)`, and any `f : EuclideanSpace ℝ (Fin n) → ℝ`,
the substitution `y = x + ε • z` gives `∫ y, f y = ε ^ n * ∫ z, f (x + ε • z)`.
Lean's total Bochner integral assigns zero to a nonintegrable integrand.
The dilation law `Measure.integral_comp_smul` contributes the factor `(ε ^ n)⁻¹` to the
integral in `z`, since the dimension is `n`. The translation by `x` preserves the
integral by `integral_add_left_eq_self`. -/
theorem integral_smul_add_eq (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin n), f y) = ε ^ n * ∫ z, f (x + ε • z) := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  -- Substitution `y = x + ε • z`: dilate by `ε` (Jacobian `ε ^ n`) then translate by `x`.
  have key : (∫ z : EuclideanSpace ℝ (Fin n), f (x + ε • z))
      = (ε ^ n)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin n), f y := by
    rw [show (∫ z : EuclideanSpace ℝ (Fin n), f (x + ε • z))
        = ∫ z, (fun w => f (x + w)) (ε • z) from rfl]
    -- dilation: `∫ z, g (ε • z) = |(ε ^ finrank)⁻¹| • ∫ w, g w`
    rw [Measure.integral_comp_smul volume (fun w : EuclideanSpace ℝ (Fin n) => f (x + w)) ε]
    rw [finrank_euclideanSpace]
    simp only [Fintype.card_fin]
    -- translation by `x` does not change the integral
    rw [integral_add_left_eq_self f x]
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hε.le n))]
    rfl
  rw [key, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hε0), one_mul]

end Commons.Analysis.Measure
