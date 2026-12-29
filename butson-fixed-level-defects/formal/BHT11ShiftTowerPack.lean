module

public import BHT11ShiftTowerDot

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace Butson.ShiftChart.Tower

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.FourierLetter

variable {r : ℕ} {ξ : ℂ}

/-- Unnormalized positive Fourier sum over the mode labels. -/
@[expose] def positive (ξ : ℂ) (f : KeyAt ℓ r → ℂ) (x : KeyAt ℓ r) : ℂ :=
  ∑ a, tone ξ (pairK a x) * f a

/-- Unnormalized negative Fourier sum over the physical frequency variables. -/
def negative (ξ : ℂ) (g : KeyAt ℓ r → ℂ) (a : KeyAt ℓ r) : ℂ :=
  ∑ x, tone ξ (-pairK a x) * g x

private theorem negpos (hz : IsPrimitiveRoot ξ ℓ) (f : KeyAt ℓ r → ℂ) (x : KeyAt ℓ r) :
    negative ξ (positive ξ f) x = volume ℓ r * f x := by
  have col (b : KeyAt ℓ r) :
      (∑ y : KeyAt ℓ r, tone ξ (-pairK x y) * (tone ξ (pairK b y) * f b)) =
      (if b=x then volume ℓ r else 0) * f b := by
    rw [← pair_delta hz b x, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [← mul_assoc, ← tone_add hz, show -pairK x y + pairK b y =
      pairK b y - pairK x y by ring]
  unfold negative positive
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [col, ite_mul, zero_mul]
  simp

private theorem posneg (hz : IsPrimitiveRoot ξ ℓ) (g : KeyAt ℓ r → ℂ) (x : KeyAt ℓ r) :
    positive ξ (negative ξ g) x = volume ℓ r * g x := by
  have col (b : KeyAt ℓ r) :
      (∑ y : KeyAt ℓ r, tone ξ (pairK y x) * (tone ξ (-pairK y b) * g b)) =
      (if x=b then volume ℓ r else 0) * g b := by
    rw [← pair_delta hz x b, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [← mul_assoc, ← tone_add hz, pair_flip y x, pair_flip y b, sub_eq_add_neg]
  unfold positive negative
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [col, ite_mul, zero_mul]
  simp

/-- Positive characters on the ordered physical slots U,Y,a; s,k,x are untouched. -/
@[expose] def build (ξ : ℂ) : ShelfAt ℓ r →ₗ[ℂ] TableAt ℓ r where
  toFun X := Matrix.of fun i j =>
    positive ξ (fun w => X w i.1.1 j.1.1 j.1.2) (i.2,j.2,i.1.2)
  map_add' := by
    intro X Y
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.add_apply, positive, Pi.add_apply,
      mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c X
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.smul_apply, positive, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro w _
    ring

/-- Extract all mode amplitudes by the negative Fourier sum before dividing by the volume. -/
def unpack (ξ : ℂ) (Y : TableAt ℓ r) : ShelfAt ℓ r := fun w s k x =>
  negative ξ (fun y => Y ((s,y.2.2),y.1) ((k,x),y.2.1)) w

theorem unpack_build (hz : IsPrimitiveRoot ξ ℓ) (X : ShelfAt ℓ r) :
    unpack ξ (build ξ X) = volume ℓ r • X := by
  funext w s k x
  exact negpos hz (fun a : KeyAt ℓ r => X a s k x) w

theorem build_unpack (hz : IsPrimitiveRoot ξ ℓ) (Y : TableAt ℓ r) :
    build ξ (unpack ξ Y) = volume ℓ r • Y := by
  apply Matrix.ext
  intro i j
  obtain ⟨⟨s,a⟩,U⟩ := i
  obtain ⟨⟨k,x⟩,Y'⟩ := j
  exact posneg hz (fun y : KeyAt ℓ r => Y ((s,y.2.2),y.1) ((k,x),y.2.1)) (U,Y',a)

/-- Fourier equivalence between the family of modes and the full physical table. -/
@[expose] def book (hz : IsPrimitiveRoot ξ ℓ) (r : ℕ) : ShelfAt ℓ r ≃ₗ[ℂ] TableAt ℓ r where
  toFun := build ξ
  invFun := fun Y => (volume ℓ r)⁻¹ • unpack ξ Y
  left_inv := by
    intro X
    dsimp only
    rw [unpack_build hz, smul_smul, inv_mul_cancel₀ (volume_ne ℓ r), one_smul]
  right_inv := by
    intro Y
    rw [map_smul, build_unpack hz, smul_smul, inv_mul_cancel₀ (volume_ne ℓ r), one_smul]
  map_add' := fun X Y => map_add (build ξ) X Y
  map_smul' := fun c X => map_smul (build ξ) c X

end Butson.ShiftChart.Tower
end
