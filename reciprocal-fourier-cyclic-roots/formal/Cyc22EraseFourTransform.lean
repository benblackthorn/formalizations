module

public import Cyc22EraseFourWave

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi

/-- Quadratic character viewed as a complex number. -/
@[expose] def X (a : F) : ℂ := (chi a : ℂ)

/-- Forward transform with the selected affine wave. -/
@[expose] def ft (q : ℂ) (w : MapKey) (z : Line) (x : F) :=
  ∑ i : F, z i * wave q w (x*i)

/-- Unnormalized backward transform with the selected affine wave. -/
@[expose] def back (q : ℂ) (w : MapKey) (z : Line) (i : F) :=
  ∑ x : F, z x * wave q w (x*(-i))

variable {q : ℂ}

theorem back_ft (hq : IsPrimitiveRoot q 22) (w : MapKey) (z : Line) (i : F) :
    back q w (ft q w z) i = 11 * z i := by
  calc
    _ = ∑ x : F, ∑ j : F, z j * wave q w (x*(j-i)) := by
      unfold back ft
      simp only [Finset.sum_mul, mul_assoc, ← wave_add hq, ← mul_add, sub_eq_add_neg]
    _ = ∑ j : F, z j * (∑ x : F, wave q w (x*(j-i))) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [orth hq, sub_eq_zero, mul_ite]; ring

theorem ft_back (hq : IsPrimitiveRoot q 22) (w : MapKey) (z : Line) (x : F) :
    ft q w (back q w z) x = 11 * z x := by
  calc
    _ = ∑ i : F, ∑ t : F, z t * wave q w (i*(x-t)) := by
      unfold ft back
      simp only [Finset.sum_mul, mul_assoc, ← wave_add hq]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro t _
      rw [show t * -i + x*i = i*(x-t) by ring]
    _ = ∑ t : F, z t * (∑ i : F, wave q w (i*(x-t))) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [orth hq, sub_eq_zero, mul_ite]; ring

/-- Negation permutation of the layer field. -/
@[expose] def reverse : F ≃ F where
  toFun x := -x
  invFun x := -x
  left_inv _ := neg_neg _
  right_inv _ := neg_neg _

theorem sum_X : ∑ t : F, X t = 0 := by
  have ha : ∀ t : F, chi (-t) = -chi t := by decide
  have e : -(∑ t : F, X t) = ∑ t : F, X t := by
    have a := Equiv.sum_comp reverse X
    change (∑ t : F, X (-t)) = ∑ t : F, X t at a
    simpa only [X, ha, Int.cast_neg, Finset.sum_neg_distrib] using a
  have h : (2 : ℂ) * (∑ t : F, X t) = 0 := by
    rw [two_mul]
    exact (congrArg (fun z => z + ∑ t : F, X t) e.symm).trans (neg_add_cancel _)
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

theorem X_mul (x y : F) : X (x*y) = X x * X y := by
  simp only [X, mul_char, Int.cast_mul]

/-- Quadratic Gauss sum for the selected wave. -/
@[expose] def tau (q : ℂ) (w : MapKey) := ∑ x : F, X x * wave q w x

theorem character_sum (q : ℂ) (w : MapKey) (d : F) :
    (∑ x : F, X x * wave q w (x*d)) = X d * tau q w := by
  by_cases hd : d = 0
  · subst d
    have hz : X 0 = 0 := by simp [X, chi]
    simp [wave_zero, sum_X, hz]
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let e : F ≃ F :=
    { toFun := fun t => t*d
      invFun := fun t => t*d⁻¹
      left_inv := by intro t; simp only [mul_assoc, mul_inv_cancel₀ hd, mul_one]
      right_inv := by intro t; simp only [mul_assoc, inv_mul_cancel₀ hd, mul_one] }
  have hu : X d * X d = 1 := by
    have h : ∀ y : F, y ≠ 0 → chi y * chi y = 1 := by decide
    simpa only [X, Int.cast_one, Int.cast_mul] using congrArg (fun n : ℤ => (n : ℂ)) (h d hd)
  have he (x : F) : X d * X (x*d) = X x := by
    rw [X_mul, mul_left_comm, hu, mul_one]
  calc
    _ = X d * (∑ x : F, X (x*d) * wave q w (x*d)) := by
      simp only [Finset.mul_sum, ← mul_assoc, he]
    _ = _ := congrArg (X d * ·) (Equiv.sum_comp e (fun x => X x * wave q w x))

/-- Backward transform of the character-weighted forward transform. -/
@[expose] def backX (q : ℂ) (w : MapKey) (z : Line) :=
  back q w (fun t => X t * ft q w z t)

theorem backX_formula (hq : IsPrimitiveRoot q 22) (w : MapKey) (z : Line) (i : F) :
    backX q w z i = (∑ j : F, z j * X (j-i)) * tau q w := by
  calc
    _ = ∑ t : F, ∑ j : F, z j * (X t * wave q w (t*(j-i))) := by
      unfold backX back ft
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro j _
      rw [sub_eq_add_neg, mul_add, wave_add hq]
      ring
    _ = ∑ j : F, z j * (∑ t : F, X t * wave q w (t*(j-i))) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp only [character_sum, Finset.sum_mul, mul_assoc]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
end
