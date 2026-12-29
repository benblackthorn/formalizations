module

public import BHP12TransposeRows
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

noncomputable section
namespace BHPrintedPair.Transfer

open BHP3Rect.Numbered (rows)
open Butson.LinearDephase (anchored)
open BHP12Block (back)
open scoped ComplexConjugate

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
variable {A : Matrix I I ℂ} {z : ℂ}

private theorem off (hz : z ≠ 0) (inv : back z A * A = 1) (i k : I) (ne : i ≠ k) :
    (∑ j, A i j * conj (A k j)) = 0 := by
  have h := Matrix.nonsing_inv_mul (back z A) (Matrix.isUnit_det_of_right_inverse inv)
  rw [Matrix.inv_eq_right_inv inv] at h
  have e := congrArg (fun M : Matrix I I ℂ => M i k) h
  change (A * back z A) i k = (1 : Matrix I I ℂ) i k at e
  rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_right ne] at e
  refine (mul_eq_zero.mp (show z * (∑ j, A i j * conj (A k j)) = 0 from ?_)).resolve_left hz
  rw [Finset.mul_sum]
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [back, Matrix.of_apply]
  ring

/-- Subtract the anchored row and column, counting their intersection only once. -/
private def center (o : I) (X : Matrix I I K) : Matrix I I K :=
  Matrix.of fun i j => X i j - X i o - X o j + X o o

omit [Fintype I] [DecidableEq I] in
private theorem reset (p o : I) (X : Matrix I I K) (h : X ∈ anchored K p) :
    center p (center o X) = X := by
  apply Matrix.ext
  intro i j
  simp only [center, Matrix.of_apply, h.1 i, h.2 j, h.1 p]
  ring

private theorem lands (σ : K →+* ℂ) (hz : z ≠ 0) (inv : back z A * A = 1)
    (o : I) (X : Matrix I I K) (hx : X ∈ rows σ A) :
    center o X ∈ rows σ A ⊓ anchored K o := by
  refine ⟨?_, ?_, ?_⟩
  · intro i k ne
    calc
      _ = (∑ j, A i j * conj (A k j) * (σ (X i j) - σ (X k j))) -
          (∑ j, A i j * conj (A k j)) * (σ (X i o) - σ (X k o)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [center, Matrix.of_apply, map_add, map_sub]
        ring
      _ = 0 := by rw [hx i k ne, off hz inv i k ne, zero_mul, sub_zero]
  · intro i
    simp [center]
  · intro j
    simp [center]

/-- Re-center by a row-plus-column gauge on the same board.
    No choice of a permutation of the marks, sites or letters is required. -/
theorem moving_rank (σ : K →+* ℂ) (hz : z ≠ 0) (inv : back z A * A = 1) (p o : I) :
    Module.finrank K ↥(rows σ A ⊓ anchored K p) =
      Module.finrank K ↥(rows σ A ⊓ anchored K o) := by
  let e : ↥(rows σ A ⊓ anchored K p) ≃ₗ[K] ↥(rows σ A ⊓ anchored K o) := {
    toFun := fun X => ⟨center o X.val, lands σ hz inv o X.val X.property.1⟩
    invFun := fun X => ⟨center p X.val, lands σ hz inv p X.val X.property.1⟩
    left_inv := fun X => Subtype.ext (reset p o X.val X.property.2)
    right_inv := fun X => Subtype.ext (reset o p X.val X.property.2)
    map_add' := by
      intro X Y
      apply Subtype.ext
      change center o (X.val + Y.val) = center o X.val + center o Y.val
      apply Matrix.ext
      intro i j
      simp only [center, Matrix.of_apply, Matrix.add_apply]
      ring
    map_smul' := by
      intro c X
      apply Subtype.ext
      change center o (c • X.val) = c • center o X.val
      apply Matrix.ext
      intro i j
      simp only [center, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  }
  exact e.finrank_eq

end BHPrintedPair.Transfer
