module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

namespace RF.CyclicRootRoles.At22.Nearby
open scoped BigOperators Matrix
noncomputable section

/-- An invertible complex derivative matrix kills no nonzero vector
    after passing its coefficients to an arbitrary complex algebra.
    In particular this applies to centered classes modulo the sum of
    a polynomial ideal and the square of its point ideal. -/
theorem derivative_coefficients_zero {σ A : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing A] [Algebra ℂ A]
    (K : Matrix σ σ ℂ) (nonzero : K.det ≠ 0) (δ : σ → A)
    (rows : ∀ j, (∑ k, algebraMap ℂ A (K j k) * δ k) = 0) : δ = 0 := by
  let L : Matrix σ σ A := (algebraMap ℂ A).mapMatrix K
  have lun : IsUnit L.det := by
    change IsUnit (((algebraMap ℂ A).mapMatrix K).det)
    rw [← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr nonzero).map (algebraMap ℂ A)
  have relation : L *ᵥ δ = 0 := by
    funext j
    rw [Matrix.mulVec_apply_eq_sum]
    exact rows j
  calc
    δ = (L⁻¹ * L) *ᵥ δ := by rw [Matrix.nonsing_inv_mul L lun, Matrix.one_mulVec]
    _ = L⁻¹ *ᵥ (L *ᵥ δ) := (Matrix.mulVec_mulVec δ L⁻¹ L).symm
    _ = 0 := by rw [relation, Matrix.mulVec_zero]

end
end RF.CyclicRootRoles.At22.Nearby
