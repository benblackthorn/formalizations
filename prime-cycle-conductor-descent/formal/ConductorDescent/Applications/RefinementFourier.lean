module

public import ConductorDescent.Applications.RefinementIdentities

/-!
# Orientation at one nonprincipal frequency

The reciprocal mixed equation has a minus sign. Consequently
the linear alternatives use the same sign in the direct case
and opposite signs when the first word is reversed.
-/

public section

namespace ConductorDescent.Refinement

open Motion

open BinaryOverlap

variable {K : Type*} [Field K] [CharP K 5] {ω : K} {j : ZMod 29}
variable {x y u v : ResidueWord}

theorem hat_add (ω : K) (j : ZMod 29) (x y : ResidueWord) :
    hat ω j (x + y) = hat ω j x + hat ω j y := by
  simp only [hat, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem hat_cross (hω : IsPrimitiveRoot ω 29) (j : ZMod 29) (u x : ResidueWord) :
    hat ω j (cross u x) = hat ω (-j) u * hat ω j x := by
  have he : cross u x = convolution (backward u) x := by
    funext t
    rw [cross, convolution, ← Equiv.sum_comp (Equiv.inv (CyclicTime 29))
      (fun i => backward u i * x (i⁻¹ * t))]
    simp only [backward, Equiv.inv_apply, inv_inv]
  rw [he, hat_product hω, hat_backward]

private theorem constant_zero (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0) (z : ZMod 5) :
    hat ω j (fun _ => z) = 0 := by
  rw [hat, ← Finset.mul_sum, ← Multiplicative.ofAdd.sum_comp]
  change _ * (∑ i : ZMod 29, χ ω (j * i)) = 0
  simp only [mul_comm j, orthogonal hω, ite_eq_right hj, mul_zero]

theorem norm_zero (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0) (h : Flat x y) :
    hat ω (-j) x * hat ω j x + hat ω (-j) y * hat ω j y = 0 := by
  obtain ⟨z, hz⟩ := h
  have he : cross x x + cross y y = fun _ => z := funext hz
  rw [← hat_cross hω, ← hat_cross hω, ← hat_add, he, constant_zero hω hj]

private theorem skew_zero (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0)
    (h : Equations x y u v) :
    (hat ω (-j) u * hat ω j x - hat ω (-j) x * hat ω j u) +
    (hat ω (-j) v * hat ω j y - hat ω (-j) y * hat ω j v) = 0 := by
  have he : cross u x - cross x u + (cross v y - cross y v) = fun _ => 0 := funext h.skewed
  rw [← hat_cross hω, ← hat_cross hω, ← hat_cross hω, ← hat_cross hω, ← hat_sub,
    ← hat_sub, ← hat_add, he, constant_zero hω hj]

theorem Equations.alternatives (h : Equations x y u v) (hω : IsPrimitiveRoot ω 29)
    (hj : j ≠ 0) :
    hat ω j u * hat ω j y - hat ω j v * hat ω j x = 0 ∨
    hat ω (-j) u * hat ω j y + hat ω j v * hat ω (-j) x = 0 := by
  apply mul_eq_zero.mp
  linear_combination (hat ω j y)^2 * norm_zero hω hj h.signs -
    (hat ω j v)^2 * norm_zero hω hj h.masks -
    (hat ω j v * hat ω j y) * skew_zero hω hj h

end ConductorDescent.Refinement
