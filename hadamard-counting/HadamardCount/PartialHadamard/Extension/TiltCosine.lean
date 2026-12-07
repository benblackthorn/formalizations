/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bounds on `|cos(x - iy)|`

`|cos(x - iy)|² = cos²x + sinh²y`. Hence `|cos(x - iy)| ≤ cos x · e^(y²)` for `|x| ≤ π/4`,
`|cos(x - iy)| ≤ cosh y` everywhere, and `|cos(x - iy)| ≤ exp(-sin²x / 2 + 0.7 y²)` for
`|y| ≤ 1`. These are the bounds of Steps 2 to 4 of the proof of Lemma 4.2 for one column.
-/

public section

namespace HadamardCount.PartialHadamard

/-- `|cos(x - iy)|² = cos²x + sinh²y`. -/
theorem tilted_cos_norm_sq (x y : ℝ) :
    ‖Complex.cos ((x : ℂ) - Complex.I * (y : ℂ))‖ ^ 2 =
      Real.cos x ^ 2 + Real.sinh y ^ 2 := by
  have harg : (x : ℂ) - Complex.I * (y : ℂ) =
      (x : ℂ) + (-(y : ℝ) : ℂ) * Complex.I := by ring
  rw [harg, Complex.cos_add_mul_I, Complex.sq_norm, Complex.normSq_apply]
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, zero_add, add_zero, zero_sub]
  rw [Real.sinh_neg, Real.cosh_neg]
  calc
    _ = (Real.cos x)^2 * (Real.cosh y)^2 + (Real.sin x)^2 * (Real.sinh y)^2 := by ring
    _ = _ := by
      rw [Real.cosh_sq]
      have hm := congrArg (fun t : ℝ => t * Real.sinh y ^ 2) (Real.sin_sq_add_cos_sq x)
      nlinarith [hm]

/-- For `|x| ≤ π/4` and every real `y`, `|cos(x - iy)| ≤ cos x · e^(y²)`. -/
theorem tilted_cos_norm_le_major (x y : ℝ) (hx : |x| ≤ Real.pi / 4) :
    ‖Complex.cos ((x : ℂ) - Complex.I * (y : ℂ))‖ ≤
      Real.cos x * Real.exp (y ^ 2) := by
  have hxb := abs_le.mp hx
  have hc0 : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc2 : (1/2 : ℝ) ≤ Real.cos x ^ 2 := by
    have hcx : 0 ≤ Real.cos (2*x) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [Real.cos_two_mul] at hcx
    linarith
  have hcy : Real.cosh (2*y) ≤ Real.exp (2 * y ^ 2) := by
    convert Real.cosh_le_exp_half_sq (2*y) using 1; ring_nf
  rw [Real.cosh_two_mul, Real.cosh_sq] at hcy
  have hy : Real.sinh y ^ 2 ≤ (Real.exp (2*y ^ 2) - 1)/2 := by linarith
  have he0 : 0 ≤ Real.exp (2 * y ^ 2) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc0 (Real.exp_pos _).le)).mp
  rw [tilted_cos_norm_sq, mul_pow, ← Real.exp_nat_mul]
  push_cast
  calc
    _ ≤ Real.cos x ^ 2 + (Real.exp (2 * y ^ 2) - 1)/2 := by linarith
    _ ≤ Real.cos x ^ 2 + Real.cos x ^ 2 * (Real.exp (2 * y ^ 2) - 1) := by
      have hh := mul_le_mul_of_nonneg_right hc2 he0
      linarith
    _ = _ := by ring

/-- `|cos(x - iy)| ≤ cosh y`. -/
theorem tilted_cos_norm_le_cosh (x y : ℝ) :
    ‖Complex.cos ((x : ℂ) - Complex.I * (y : ℂ))‖ ≤ Real.cosh y := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).mp
  rw [tilted_cos_norm_sq, Real.cosh_sq]
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]

private theorem sinh_le_mul_sinh_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.sinh t ≤ t * Real.sinh 1 := by
  rw [Real.sinh_eq_tsum t, Real.sinh_eq_tsum 1, ← tsum_mul_left]
  apply (Real.hasSum_sinh t).summable.tsum_le_tsum _
    ((Real.hasSum_sinh 1).summable.mul_left t)
  intro i
  simp only [one_pow]
  have hp : t ^ (2*i+1) ≤ t := by
    rw [pow_succ]
    exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right hp (by positivity)

private theorem sinh_one_le_fiftynine_fiftieths : Real.sinh 1 ≤ (59 : ℝ)/50 := by
  have he : Real.exp 1 ≤ (87 : ℝ)/32 := by
    linarith [Real.exp_one_lt_d9]
  have hin : (32 : ℝ) / 87 ≤ (Real.exp 1)⁻¹ := by
    have hin := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 87/32) (Real.exp_pos 1)).2 he
    simpa using hin
  rw [Real.sinh_eq, Real.exp_neg]
  linarith

/-- For `|y| ≤ 1`, `|cos(x - iy)| ≤ exp(-sin²x / 2 + 0.7 y²)`: the bound of Step 4 of the proof of
Lemma 4.2. -/
theorem tilted_cos_norm_le_outer (x y : ℝ) (hy : |y| ≤ 1) :
    ‖Complex.cos ((x : ℂ) - Complex.I * (y : ℂ))‖ ≤
      Real.exp (-(Real.sin x)^2/2 + (7/10 : ℝ)*y^2) := by
  have hsabs : |Real.sinh y| ≤ |y| * (59/50 : ℝ) := by
    have he : |Real.sinh y| = Real.sinh |y| := by
      by_cases h : 0 ≤ y
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
      · rw [abs_of_neg (lt_of_not_ge h), Real.sinh_neg,
          abs_of_nonpos (Real.sinh_nonpos_iff.mpr (le_of_not_ge h))]
    rw [he]
    exact (sinh_le_mul_sinh_one (abs_nonneg _) hy).trans
      (mul_le_mul_of_nonneg_left sinh_one_le_fiftynine_fiftieths (abs_nonneg _))
  have hs : Real.sinh y ^ 2 ≤ (7/5 : ℝ) * y ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsabs 2
    simp only [mul_pow, sq_abs] at hsq
    nlinarith [sq_nonneg y]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [tilted_cos_norm_sq, ← Real.exp_nat_mul]
  push_cast
  let a : ℝ := -(Real.sin x)^2/2 + (7/10 : ℝ)*y^2
  change Real.cos x ^ 2 + Real.sinh y ^ 2 ≤ Real.exp (2*a)
  have hh := Real.add_one_le_exp (2*a)
  dsimp [a] at hh ⊢
  linarith [Real.sin_sq_add_cos_sq x]

end HadamardCount.PartialHadamard
