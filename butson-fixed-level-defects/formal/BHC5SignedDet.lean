module

public import BHP3CharacterCarrier
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import BHP3GaussMotions

public section

/-! Actual four-corner matrix on Site. Doubling moves both physical
indices by the same permutation. This need not preserve a general
matrix's determinant if one moves only its rows or only its columns. -/

noncomputable section
open BHP3Rect
open scoped ComplexConjugate
namespace Butson.SheetMeasure

private theorem phase_neg (χ : Phase ℂ) (x : F) :
    χ.val (-x) = conj (χ.val x) := by
  have fifth : χ.val x ^ 5 = 1 := by
    have z : (x + x) + (x + x) + x = 0 := by
      calc
        _ = 5 * x := by ring
        _ = 0 := by rw [BHP3Rect.five_zero, zero_mul]
    calc
      _ = χ.val ((x + x) + (x + x) + x) := by simp only [χ.add]; ring
      _ = 1 := by rw [z, χ.zero]
  have norm : ‖χ.val x‖ = 1 := by
    let r := ‖χ.val x‖
    have h : 0 ≤ r := norm_nonneg _
    have q : 0 < r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by positivity
    have e : (r - 1) * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) = 0 := by
      calc
        _ = r ^ 5 - 1 := by ring
        _ = 0 := by
          unfold r
          rw [← Complex.norm_pow, fifth, Complex.norm_def, map_one, Real.sqrt_one, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (ne_of_gt q))
  have unit : χ.val x * conj (χ.val x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm, one_pow, Complex.ofReal_one]
  calc
    _ = χ.val (-x) * (χ.val x * conj (χ.val x)) := by rw [unit, mul_one]
    _ = _ := by rw [← mul_assoc, ← χ.add, neg_add_cancel, χ.zero, one_mul]

theorem det_doubling (χ : Phase ℂ) (b : ℂ) (u : F) :
    (literal χ b (2 * u)).det = (literal χ b u).det := by
  have move : literal χ b (2 * u) =
      (literal χ b u).submatrix Transport.d Transport.d := by
    apply Matrix.ext
    intro i j
    have move_arg : 2 * u * rect i j = u * (2 * rect i j) := by ring
    simp only [Matrix.submatrix_apply, literal, Matrix.of_apply, Transport.d_rect, move_arg]
  rw [move, Matrix.det_submatrix_equiv_self]

/-- Use the actual normalized matrix at u, not a characteristic polynomial
or a determinant history. Only the supplied unitary product is needed. -/
theorem literal_det_square (χ : Phase ℂ) (u : F)
    (hu : literal χ (10 : ℂ)⁻¹ u * (literal χ (10 : ℂ)⁻¹ u).conjTranspose = 1) :
    (literal χ (10 : ℂ)⁻¹ u).det ^ 2 = 1 := by
  have twice : 2 * (2 * u) = -u := by
    calc
      _ = 5 * u - u := by ring
      _ = _ := by rw [BHP3Rect.five_zero, zero_mul, zero_sub]
  have mirror : (literal χ (10 : ℂ)⁻¹ u).conjTranspose =
      (literal χ (10 : ℂ)⁻¹ (-u)).transpose := by
    apply Matrix.ext
    intro i j
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def]
    simp only [literal, Matrix.of_apply, map_mul, map_inv₀, Complex.conj_ofNat, neg_mul, phase_neg]
  have h := congrArg Matrix.det hu
  rw [Matrix.det_mul, Matrix.det_one, mirror, Matrix.det_transpose, ← twice,
    det_doubling, det_doubling] at h
  exact (pow_two _).trans h

end Butson.SheetMeasure
end
