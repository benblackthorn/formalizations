module

public import BHP9MinusGate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

public section

/- The 36-slot first-station minus test.  The 68/3 estimate is an input.
   This lemma proves an original nonzero cell, not the determinant or M. -/
namespace BHP9.Packing.AutomaticMinus

open Matrix
open scoped Matrix

variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
private theorem positive (A : Matrix J J ℂ) : 0 ≤ (Aᴴ * A).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add]
  simpa only [Complex.normSq_apply] using Complex.normSq_nonneg (A k i)

private theorem impossible (W X : Matrix J J ℂ) (t : ℝ)
    (card : Fintype.card J = 36) (ht : t ≠ 2)
    (hw : Wᴴ * W = 1) (hx : X * Xᴴ = 1) (hww : W * W = X)
    (tr : X.trace = 30 + 3 * (t : ℂ)) (small : W.trace.re ≤ 68 / 3)
    (zero : (W - 1) * (X^2 - (t : ℂ) • X + 1) = 0) : False := by
  let T := X + Xᴴ - (t : ℂ) • (1 : Matrix J J ℂ)
  let c : ℂ := 2 - (t : ℂ)
  have cn : c ≠ 0 := by
    change (2 : ℂ) - (t : ℂ) ≠ 0
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact sub_ne_zero.mpr (Ne.symm ht)
  have ic : star (c⁻¹) = c⁻¹ := by
    have rc : c = ((2 - t : ℝ) : ℂ) := by
      simp only [c, Complex.ofReal_sub, Complex.ofReal_ofNat]
    rw [rc, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have tc : Tᴴ = T := by
    simp only [T, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    rw [add_comm Xᴴ X]
  have reduction : (X^2 - (t : ℂ) • X + 1) * Xᴴ = T := by
    simp only [T, pow_two, add_mul, sub_mul, Matrix.smul_mul, mul_assoc,
      hx, one_mul, mul_one]
    abel
  have wt : W * T = T := by
    have z := congrArg (fun A : Matrix J J ℂ => A * Xᴴ) zero
    change (W - 1) * (X^2 - (t : ℂ) • X + 1) * Xᴴ = 0 * Xᴴ at z
    rw [mul_assoc, reduction, sub_mul, one_mul, zero_mul, sub_eq_zero] at z
    exact z
  let P := c⁻¹ • T
  have pc : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_smul, ic, tc]
  have wp : W * P = P := by simp only [P, Matrix.mul_smul, wt]
  have aw : Wᴴ * P = P := by
    calc
      Wᴴ * P = Wᴴ * (W * P) := by rw [wp]
      _ = P := by rw [← mul_assoc, hw, one_mul]
  have pw : P * W = P := by
    simpa only [Matrix.conjTranspose_mul, pc, Matrix.conjTranspose_conjTranspose]
      using congrArg (fun A : Matrix J J ℂ => Aᴴ) aw
  have xp : X * P = P := by rw [← hww, mul_assoc, wp, wp]
  have ax : Xᴴ * P = P := by
    rw [← hww, Matrix.conjTranspose_mul, mul_assoc, aw, aw]
  have tp : T * P = c • P := by
    simp only [T, c, sub_mul, add_mul, Matrix.smul_mul, one_mul,
      xp, ax, sub_smul, two_smul]
  have pp : P * P = P := by
    change (c⁻¹ • T) * P = P
    rw [Matrix.smul_mul, tp, smul_smul, inv_mul_cancel₀ cn, one_smul]
  have trOne : Matrix.trace (1 : Matrix J J ℂ) = 36 := by
    rw [Matrix.trace_one, card]; norm_num
  have tt : T.trace = c * 30 := by
    simp only [T, c, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_conjTranspose, smul_eq_mul, trOne, tr, Complex.star_def,
      map_add, map_mul, Complex.conj_ofNat, Complex.conj_ofReal]
    ring
  have pt : P.trace = 30 := by
    change Matrix.trace (c⁻¹ • T) = _
    rw [Matrix.trace_smul, smul_eq_mul, tt, ← mul_assoc, inv_mul_cancel₀ cn, one_mul]
  let V := W - P - P
  have vv : Vᴴ * V = 1 := by
    simp only [V, Matrix.conjTranspose_sub, pc, sub_mul, mul_sub,
      hw, aw, pw, pp]
    abel
  have vtr : V.trace = W.trace - 30 - 30 := by
    simp only [V, Matrix.trace_sub, pt]
  have nn := positive (V + 1)
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, add_mul, mul_add,
    one_mul, mul_one, vv, Matrix.trace_add, Matrix.trace_conjTranspose,
    trOne, vtr, Complex.star_def, Complex.add_re, Complex.conj_re, Complex.sub_re] at nn
  have n30 : (30 : ℂ).re = 30 := by rw [← Complex.ofReal_ofNat 30, Complex.ofReal_re]
  have n36 : (36 : ℂ).re = 36 := by rw [← Complex.ofReal_ofNat 36, Complex.ofReal_re]
  rw [n30, n36] at nn
  linarith

theorem hit (U : Matrix J J ℂ) (t : ℝ)
    (card : Fintype.card J = 36) (ht : t ≠ 2)
    (left : Uᴴ * U = 1) (right : U * Uᴴ = 1)
    (tr : (U^4).trace = 30 + 3 * (t : ℂ))
    (small : (U^2).trace.re ≤ 68 / 3) :
    ∃ i j : J, MinusGate.test U t i j ≠ 0 := by
  by_contra missing
  have zero : MinusGate.test U t = 0 := by
    apply Matrix.ext
    intro i j
    by_contra h
    exact missing ⟨i, j, h⟩
  have l2 : (U^2)ᴴ * U^2 = 1 := by
    rw [pow_two, Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc Uᴴ U U,
      left, one_mul, left]
  have r2 : U^2 * (U^2)ᴴ = 1 := by
    rw [pow_two, Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc U Uᴴ Uᴴ,
      right, one_mul, right]
  have ww : U^2 * U^2 = U^4 := by rw [← pow_add]
  have r4 : U^4 * (U^4)ᴴ = 1 := by
    rw [← ww, Matrix.conjTranspose_mul, mul_assoc,
      ← mul_assoc (U^2) (U^2)ᴴ (U^2)ᴴ, r2, one_mul, r2]
  apply impossible (U^2) (U^4) t card ht l2 r4 ww tr small
  rw [← pow_mul]
  exact zero

end BHP9.Packing.AutomaticMinus
