module

public import Cyclic22ThetaColumnImages
public import Cyclic22PositiveFourierOrthogonality
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi

/-! The square and inverse of the explicit C22 conjugate-linear map. No matrix library or
coefficient-relation assembly. -/

public section

open scoped BigOperators ComplexConjugate

namespace Legendre.Kary.Signed.Cyclic22Shore

theorem complex22_ne_zero : (22 : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by decide : (22 : ℕ) ≠ 0)

/-- The actual pointwise Θ used for the two positive Fourier shores. -/
@[expose] noncomputable def fourierTheta22 (q : ℂ) (v : Fin 22 → ℂ) : Fin 22 → ℂ :=
  theta22 (starRingEnd ℂ) (positiveFourier22 q) v

/-- The second conjugation cancels, leaving F times its entrywise conjugate. -/
theorem fourierTheta22_sq {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (v : Fin 22 → ℂ) (x : Fin 22) :
    fourierTheta22 q (fourierTheta22 q v) x = v x / 22 := by
  let F := positiveFourier22 q
  have hOrth (i j : Fin 22) :
      (∑ y : Fin 22, F i y * conj (F y j)) = if i = j then 22 else 0 :=
    positive_fourier22_mul_conj hq i j
  have hBar (y : Fin 22) :
      conj (fourierTheta22 q v y) = (∑ j : Fin 22, conj (F y j) * v j) / 22 := by
    change conj ((∑ j : Fin 22, F y j * conj (v j)) / 22) = _
    simp only [map_div₀, map_sum, map_mul, Complex.conj_ofNat, Complex.conj_conj]
  change (∑ y : Fin 22, F x y * conj (fourierTheta22 q v y)) / 22 = v x / 22
  apply congrArg (fun t : ℂ => t / 22)
  simp only [hBar]
  calc
    _ = (∑ y : Fin 22, F x y * (∑ j : Fin 22, conj (F y j) * v j)) / 22 := by
      simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ = (∑ j : Fin 22, (∑ y : Fin 22, F x y * conj (F y j)) * v j) / 22 := by
      apply congrArg (fun t : ℂ => t / 22)
      calc
        _ = ∑ y : Fin 22, ∑ j : Fin 22, (F x y * conj (F y j)) * v j := by
          simp only [Finset.mul_sum, mul_assoc]
        _ = ∑ j : Fin 22, ∑ y : Fin 22, (F x y * conj (F y j)) * v j := Finset.sum_comm
        _ = _ := by simp only [Finset.sum_mul]
    _ = (∑ j : Fin 22, (if x = j then (22 : ℂ) else 0) * v j) / 22 := by
      simp only [hOrth]
    _ = (22 : ℂ) * v x / 22 := by
      apply congrArg (fun t : ℂ => t / 22)
      calc
        _ = (if x = x then (22 : ℂ) else 0) * v x := by
          apply Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
          intro j _ hj
          simp only [ite_eq_right hj.symm, zero_mul]
        _ = _ := by rw [ite_eq_left rfl]
    _ = _ := by rw [mul_comm (22 : ℂ) (v x), mul_div_cancel_right₀ _ complex22_ne_zero]

theorem fourierTheta22_injective {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    Function.Injective (fourierTheta22 q) := by
  intro u v h
  funext x
  have hh := congrArg (fun w : Fin 22 → ℂ => fourierTheta22 q w x) h
  change fourierTheta22 q (fourierTheta22 q u) x =
    fourierTheta22 q (fourierTheta22 q v) x at hh
  rw [fourierTheta22_sq hq u x, fourierTheta22_sq hq v x] at hh
  simpa only [div_mul_cancel₀ (u x) complex22_ne_zero,
    div_mul_cancel₀ (v x) complex22_ne_zero] using congrArg (fun t : ℂ => t * 22) hh

theorem fourierTheta22_add (q : ℂ) (u v : Fin 22 → ℂ) :
    fourierTheta22 q (u + v) = fourierTheta22 q u + fourierTheta22 q v := by
  funext x
  change (∑ y : Fin 22, positiveFourier22 q x y * conj (u y + v y)) / 22 =
    (∑ y : Fin 22, positiveFourier22 q x y * conj (u y)) / 22 +
      (∑ y : Fin 22, positiveFourier22 q x y * conj (v y)) / 22
  simp only [map_add, mul_add, Finset.sum_add_distrib, add_div]

theorem fourierTheta22_smul (q a : ℂ) (v : Fin 22 → ℂ) :
    fourierTheta22 q (a • v) = (starRingEnd ℂ a) • fourierTheta22 q v := by
  funext x
  change (∑ y : Fin 22, positiveFourier22 q x y * conj (a * v y)) / 22 =
    conj a * ((∑ y : Fin 22, positiveFourier22 q x y * conj (v y)) / 22)
  rw [← mul_div_assoc]
  apply congrArg (fun t : ℂ => t / 22)
  simp only [map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact mul_left_comm (positiveFourier22 q x y) (conj a) (conj (v y))

/-- The inverse is Θ applied to the input scaled by 22. -/
@[expose] noncomputable def fourierTheta22Equiv {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (Fin 22 → ℂ) ≃ₛₗ[starRingEnd ℂ] (Fin 22 → ℂ) := by
  let g : (Fin 22 → ℂ) → (Fin 22 → ℂ) :=
    fun v => fourierTheta22 q (fun y => v y * 22)
  have hr (v : Fin 22 → ℂ) : fourierTheta22 q (g v) = v := by
    funext x
    change fourierTheta22 q (fourierTheta22 q (fun y => v y * 22)) x = v x
    rw [fourierTheta22_sq hq, mul_div_cancel_right₀ _ complex22_ne_zero]
  exact
    { toFun := fourierTheta22 q
      invFun := g
      left_inv := fun v => fourierTheta22_injective hq (hr (fourierTheta22 q v))
      right_inv := hr
      map_add' := fourierTheta22_add q
      map_smul' := fourierTheta22_smul q }

/-- Evaluation of the equivalence on a vector. -/
theorem fourierTheta22Equiv_apply {q : ℂ} (hq : IsPrimitiveRoot q 22) (v : Fin 22 → ℂ) :
    fourierTheta22Equiv hq v = theta22 (starRingEnd ℂ) (positiveFourier22 q) v := rfl

end Legendre.Kary.Signed.Cyclic22Shore
