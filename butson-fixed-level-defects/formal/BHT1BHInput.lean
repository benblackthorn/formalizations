module

public import BHC5BalanceTensor
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

/- No column orthogonality, modulus or primitive-root witness is part
   of the user's input. The nonempty square size justifies scaling. -/
namespace Butson.TensorScale.Literal

open scoped ComplexConjugate
open Butson.SheetMeasure.Physical (Balanced)

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

theorem balance_of_bh (H : Matrix I I ℂ) (hk : 0 < k) (hn : 2 ≤ Fintype.card I)
    (ht : ∀ i j, H i j ^ k = 1)
    (gram : H * H.conjTranspose = (Fintype.card I : ℂ) • (1 : Matrix I I ℂ)) :
    Balanced H := by
  let n : ℂ := Fintype.card I
  have nz : n ≠ 0 := by
    unfold n
    exact_mod_cast (show Fintype.card I ≠ 0 by omega)
  have right : H * (n⁻¹ • H.conjTranspose) = 1 := by
    rw [Matrix.mul_smul,gram]
    change n⁻¹ • (n • (1 : Matrix I I ℂ)) = _
    rw [smul_smul,inv_mul_cancel₀ nz,one_smul]
  have left : (n⁻¹ • H.conjTranspose) * H = 1 := by
    rw [← Matrix.inv_eq_right_inv (A := H) (B := n⁻¹ • H.conjTranspose) right]
    exact Matrix.nonsing_inv_mul (A := H)
      (Matrix.isUnit_det_of_right_inverse (A := H) (B := n⁻¹ • H.conjTranspose) right)
  have other : H.conjTranspose * H = n • (1 : Matrix I I ℂ) := by
    rw [Matrix.smul_mul] at left
    have t := congrArg (fun M : Matrix I I ℂ => n • M) left
    change n • (n⁻¹ • (H.conjTranspose * H)) = n • (1 : Matrix I I ℂ) at t
    rwa [smul_smul,mul_inv_cancel₀ nz,one_smul] at t
  have diag (i j : I) : n * (1 : Matrix I I ℂ) i j = if i = j then n else 0 := by
    rw [Matrix.one_apply]
    split <;> simp
  constructor
  · intro i j
    have norm : ‖H i j‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg (H i j)) hk.ne').mp
        (by rw [← norm_pow,ht,norm_one])
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm]
    simp
  · intro i j
    have t := congrArg (fun M : Matrix I I ℂ => M i j) gram
    change (H * H.conjTranspose) i j = n * (1 : Matrix I I ℂ) i j at t
    rw [Matrix.mul_apply,diag] at t
    simpa only [Matrix.conjTranspose_apply,Complex.star_def] using t
  · intro i j
    have t := congrArg (fun M : Matrix I I ℂ => M j i) other
    change (H.conjTranspose * H) j i = n * (1 : Matrix I I ℂ) j i at t
    rw [Matrix.mul_apply,diag] at t
    have e : (∑ s, conj (H s j) * H s i) = if j = i then n else 0 := by
      simpa only [Matrix.conjTranspose_apply,Complex.star_def] using t
    refine (Finset.sum_congr rfl (fun s _ => mul_comm (H s i) (conj (H s j)))).trans
      (e.trans ?_)
    by_cases h : i = j
    · subst j; rfl
    rw [ite_eq_right (Ne.symm h),ite_eq_right h]

end Butson.TensorScale.Literal
