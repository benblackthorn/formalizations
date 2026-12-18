module

public import ConductorDescent.Applications.MotionHat
public import ConductorDescent.Applications.MotionAffine
import ConductorDescent.Applications.MotionQuadratic
import ConductorDescent.Applications.TimeConjugation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Choosing the orientation at each frequency

Vanishing of the pooled autocorrelation of the digit pencil
imposes a product of two linear equations at each character.
-/

public section

namespace ConductorDescent.Motion

/-- The height word in the coefficient field. -/
@[expose]
def reduction (U : Heights) : ResidueWord := fun i => U i

/-- Reverse time exactly when the chosen bit is true. -/
@[expose]
def orient (b : Bool) (u : ResidueWord) : ResidueWord := if b then backward u else u

/-- The linear comparison of digits with the height masks. -/
@[expose]
def discrepancy (U V : Heights) (u v : ResidueWord) (b : Bool) : ResidueWord :=
  convolution (orient b u) (reduction V) - convolution v (orient b (reduction U))

variable {K : Type*} [Field K] [CharP K 5] {ω : K}

private theorem cross_eq (u : ResidueWord) : cross u u = convolution (backward u) u := by
  funext t
  rw [cross, convolution, ← Equiv.sum_comp (Equiv.inv (CyclicTime 29))
    (fun i => backward u i * u (i⁻¹ * t))]
  simp only [backward, Equiv.inv_apply, inv_inv]

private theorem hat_pooled (hω : IsPrimitiveRoot ω 29) (j : ZMod 29) (u v : ResidueWord)
    (h : ∀ t, cross u u t + cross v v t = 0) :
    hat ω j u * hat ω (-j) u + hat ω j v * hat ω (-j) v = 0 := by
  have he : cross u u + cross v v = 0 := funext h
  have hh := congrArg (hat ω j) he
  have ha (r s : ResidueWord) : hat ω j (r + s) = hat ω j r + hat ω j s := by
    simp only [hat, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hz : hat ω j 0 = 0 := by simp [hat]
  rw [ha, hz, cross_eq, cross_eq, hat_product hω, hat_product hω, hat_backward,
    hat_backward, mul_comm, mul_comm (hat ω (-j) v)] at hh
  exact hh

private theorem hat_affine (ω : K) (j : ZMod 29) (u : ResidueWord) (U : Heights) (c : ZMod 5) :
    hat ω j (affine u U c) =
      hat ω j u + ZMod.castHom (dvd_refl 5) K c * hat ω j (reduction U) := by
  simp only [hat, affine, reduction, map_add, map_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem Pencil.orientation {U V : Heights} {u v : ResidueWord} (h : Pencil U V u v)
    (hω : IsPrimitiveRoot ω 29) (j : ZMod 29) :
    ∃ b, hat ω j (discrepancy U V u v b) = 0 := by
  have hp (c) := hat_pooled hω j _ _ (h c)
  simp_rw [hat_affine] at hp
  have h₀ := hp 0
  have h₁ := hp 1
  have h₂ := hp (-1)
  simp only [map_zero, map_one, map_neg, zero_mul, one_mul, neg_mul, add_zero,
    ← sub_eq_add_neg] at h₀ h₁ h₂
  rcases alternatives (Progression.two_ne K) _ _ _ _ _ _ _ _ h₀ h₁ h₂ with he | he
  · refine ⟨false, ?_⟩
    rw [discrepancy, hat_sub, hat_product hω, hat_product hω]
    exact he
  refine ⟨true, ?_⟩
  simp only [discrepancy, hat_sub, hat_product hω, orient, ite_true, hat_backward]
  exact he

end ConductorDescent.Motion
