module

public import BHMainExceptionalLetter
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse


public section

noncomputable section

namespace BHMain.Exceptional
open BHT11Amplify BHT11Levels
open scoped ComplexConjugate BigOperators

variable {I : Type} [Fintype I]

variable [Nonempty I] [DecidableEq I]

open Matrix in
omit [Nonempty I] in
theorem reverse_square {A B : Matrix I I ℂ} (h : A * B = 1) : B * A = 1 :=
  mul_eq_one_comm.2 h

theorem columns {H : Matrix I I ℂ} (hh : hadamard H) :
    ∀ j b, j ≠ b → (∑ l, H l j * conj (H l b)) = 0 := by
  let n := (Fintype.card I : ℂ)
  have nz : n ≠ 0 := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos (α := I)).ne'
  let R : Matrix I I ℂ := Matrix.of fun j t => n⁻¹ * conj (H t j)
  have left : H * R = 1 := by
    apply Matrix.ext
    intro i t
    rw [Matrix.mul_apply, Matrix.one_apply]
    calc
      _ = n⁻¹ * (∑ j, H i j * conj (H t j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change H i j * (n⁻¹ * conj (H t j)) = _
        ring
      _ = _ := by
        by_cases e : i = t
        · subst t
          rw [ite_eq_left rfl, hh.2.1]
          exact inv_mul_cancel₀ nz
        · rw [ite_eq_right e, hh.2.2 _ _ e, mul_zero]
  have right := reverse_square left
  intro j b ne
  have h : n⁻¹ * (∑ l, H l j * conj (H l b)) = 0 := by
    calc
      _ = (R * H) b j := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        change _ = (n⁻¹ * conj (H l b)) * H l j
        ring
      _ = 0 := by rw [right, Matrix.one_apply, ite_eq_right (Ne.symm ne)]
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero nz)

end BHMain.Exceptional
