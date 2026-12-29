module

public import BHP9CubicSplit
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

import BHT1StrictPeak
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.Abel

public section

/- The admissible scalar interval is a consequence, not an input. -/
noncomputable section
namespace BHP9.Packing
open Butson.TensorScale.Index (gram cells gram_cells deviation)
open scoped ComplexConjugate

variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem frobenius_pos (Z : Matrix J J ℂ) : 0 ≤ (star Z * Z).trace.re := by
  have eq := deviation (cells Z) (fun _ => 0)
  rw [gram_cells] at eq
  have h : 0 ≤ ∑ i, ‖cells Z i - (0 : ℂ)‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [eq] at h
  simpa [gram] using h

variable {X : Matrix J J ℂ} {t : ℝ}

omit [DecidableEq J] in
theorem adjoint_trace (tr : X.trace = 30 + 3 * (t : ℂ)) : (star X).trace = X.trace := by
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def, tr]
  simp [map_ofNat]

theorem difference_trace (hX : star X * X = 1) (n : Fintype.card J = 36)
    (tr : X.trace = 30 + 3 * (t : ℂ)) :
    (star (X-1) * (X-1)).trace = ((6*(2-t) : ℝ) : ℂ) := by
  rw [star_sub, star_one, sub_mul, mul_sub, hX, mul_one, one_mul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_one, n, adjoint_trace tr, tr]
  push_cast
  ring

theorem reciprocal (hX : star X * X = 1) (c : cubic X (t : ℂ)) :
    (X + star X) * (X-1) = (t : ℂ) • (X-1) := by
  have comm : lower X (t : ℂ) * X = X * lower X (t : ℂ) := by
    simp only [lower,pow_two,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,
      Matrix.mul_smul,Matrix.smul_mul,mul_assoc]
  have h : lower X (t : ℂ) * (X-1) = 0 := by
    unfold cubic at c
    rw [sub_mul,one_mul] at c
    rw [mul_sub,mul_one,comm,c]
  have e : star X * lower X (t : ℂ) = X + star X - (t : ℂ) • (1 : Matrix J J ℂ) := by
    rw [lower, mul_add, mul_sub, pow_two, ← mul_assoc, hX, one_mul,
      Matrix.mul_smul, hX, mul_one]
    abel
  have z := congrArg (fun P => star X * P) h
  change star X * (lower X (t : ℂ) * (X-1)) = star X * 0 at z
  rw [mul_zero, ← mul_assoc, e, sub_mul, Matrix.smul_mul, one_mul, sub_eq_zero] at z
  exact z

theorem square_energy (hX : star X * X = 1) (c : cubic X (t : ℂ)) :
    let D := X-1
    let Z := (X+1)*D
    star Z * Z = (2 + (t : ℂ)) • (star D * D) := by
  let D := X-1
  have e : star (X+1) * (X+1) =
      (2 : ℂ) • (1 : Matrix J J ℂ) + (X + star X) := by
    simp only [star_add,star_one,add_mul,mul_add,hX,mul_one,one_mul,two_smul]
    abel
  change star ((X+1)*D) * ((X+1)*D) = (2 + (t : ℂ)) • (star D * D)
  have r : (X + star X)*D = (t : ℂ) • D := reciprocal hX c
  rw [star_mul,mul_assoc,← mul_assoc (star (X+1)) (X+1) D, e,
    add_mul, Matrix.smul_mul, one_mul, r, ← add_smul, Matrix.mul_smul]

theorem interval (hX : star X * X = 1) (n : Fintype.card J = 36)
    (tr : X.trace = 30 + 3 * (t : ℂ)) (c : cubic X (t : ℂ))
    (nt : ¬ IsIntegral ℤ (t : ℂ)) : -2 < t ∧ t < 2 := by
  have ne2 : t ≠ 2 := by
    intro e
    apply nt
    rw [e,Complex.ofReal_ofNat,show (2 : ℂ) = 1+1 by norm_num]
    exact (isIntegral_one : IsIntegral ℤ (1 : ℂ)).add isIntegral_one
  have nen : t ≠ -2 := by
    intro e
    apply nt
    rw [e,Complex.ofReal_neg,Complex.ofReal_ofNat,show (2 : ℂ) = 1+1 by norm_num]
    exact ((isIntegral_one : IsIntegral ℤ (1 : ℂ)).add isIntegral_one).neg
  have f := frobenius_pos (X-1)
  rw [difference_trace hX n tr,Complex.ofReal_re] at f
  have hi : t < 2 := lt_of_le_of_ne (by linarith) ne2
  have f' := frobenius_pos ((X+1)*(X-1))
  have energy : (star ((X+1)*(X-1)) * ((X+1)*(X-1))).trace =
      (((2+t)*(6*(2-t)) : ℝ) : ℂ) := by
    rw [square_energy hX c, Matrix.trace_smul, smul_eq_mul, difference_trace hX n tr]
    push_cast
    rfl
  rw [energy,Complex.ofReal_re] at f'
  have lo : -2 ≤ t := by
    by_contra! l
    exact (not_lt_of_ge f') (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  exact ⟨lt_of_le_of_ne lo (Ne.symm nen),hi⟩

end BHP9.Packing
end
