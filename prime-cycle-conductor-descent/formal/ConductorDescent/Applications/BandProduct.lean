module

public import ConductorDescent.Applications.BandPolynomial
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reading one displacement from the product

Index an ordered pair of sites by its starting point and
its lag. The time factor of the product at these sites
depends only on that lag.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Polynomial BinaryOverlap

variable {U V : Heights} {a b : ℤ} {w : ℕ}
variable {K : Type*} [Field K] {ω : K} {j : ZMod 29}

private theorem terms (h : Band U a w) (hω : IsPrimitiveRoot ω 29) (j : ZMod 29)
    (i t : CyclicTime 29) :
    C (χ ω (j * i.toAdd)) * X ^ (U i - a).toNat *
      (C (χ ω (-j * (i * t).toAdd)) * X ^ ((-U) (i * t) - -(a + w)).toNat) =
      C (χ ω (-j * t.toAdd)) * X ^ (w + difference U t i).toNat := by
  have he : (U i - a).toNat + ((-U) (i * t) - -(a + w)).toNat =
      (w + difference U t i).toNat := by
    rw [difference, Pi.neg_apply]
    have := h.limits i
    have := h.limits (i * t)
    omega
  rw [mul_mul_mul_comm, ← pow_add, he, ← map_mul, ← char_add hω, toAdd_mul, mul_add,
    neg_mul, ← add_assoc, add_neg_cancel, zero_add]

theorem Band.product (h : Band U a w) (hω : IsPrimitiveRoot ω 29) (j : ZMod 29) :
    rowPoly ω j U a * dualPoly ω j U a w =
      ∑ t, ∑ i, C (χ ω (-j * t.toAdd)) * X ^ (w + difference U t i).toNat := by
  rw [dualPoly, rowPoly, rowPoly, Finset.sum_mul_sum, Finset.sum_comm (f :=
    fun t i => C (χ ω (-j * t.toAdd)) * X ^ (w + difference U t i).toNat)]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply Fintype.sum_equiv (Equiv.mulLeft i).symm
  intro k
  obtain ⟨t, rfl⟩ := (Equiv.mulLeft i).surjective k
  rw [Equiv.symm_apply_apply]
  exact terms h hω j i t

variable [CharP K 5]

theorem Band.product_coeff (h : Band U a w) (hω : IsPrimitiveRoot ω 29)
    (j : ZMod 29) (n : ℕ) :
    (rowPoly ω j U a * dualPoly ω j U a w).coeff n =
    ∑ t, (ZMod.castHom (dvd_refl 5) K)
      (∑ i, if n = (w + difference U t i).toNat then 1 else 0) *
      χ ω (-j * t.toAdd) := by
  rw [h.product hω, finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [finsetSum_coeff, map_sum, Finset.sum_mul, coeff_C_mul_X_pow, apply_ite,
    map_one, map_zero, ite_mul, one_mul, zero_mul]

end ConductorDescent.HeightFactors
