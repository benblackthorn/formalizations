/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Step 3 of the proof of Lemma 4.3: trigonometric bounds

The constant `α₀ = 1/100` and the scalar inequalities of the recursion for the moments
`f_m`: the identity `sin²(x + s a) = cos(2a) sin²x + sin²a + (s/2) sin(2a) sin(2x)` for
`s = ±1`, and bounds on the exponent of one step for small angles `|a| ≤ 1/8` and for
moderate angles `1/8 ≤ |a| ≤ π/2 - 1/8`.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

/-- The constant `α₀ = 1/100` of Step 3 of the proof of Lemma 4.3. -/
@[expose]
noncomputable def alphaZero : ℝ := 1 / 100

theorem sin_sq_near_zero_lower {x : ℝ} (hx : |x| ≤ 1 / 8) :
    (497 / 500 : ℝ) * x^2 ≤ (Real.sin x)^2 := by
  wlog h₀ : 0 ≤ x
  · simpa [Real.sin_neg, abs_neg] using this (x := -x) (by simpa using hx) (by linarith)
  rw [abs_of_nonneg h₀] at hx
  have hsq : x^2 ≤ (1 / 64 : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1 / 8 + x by linarith)]
  have hcoef : (997 / 1000 : ℝ) * x ≤ Real.sin x := by
    have hmul := mul_le_mul_of_nonneg_right hsq h₀
    linarith [Real.sin_ge_sub_cube h₀, show x^2 * x = x^3 by ring]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (997 / 1000 : ℝ) * x) hcoef 2
  nlinarith [sq_nonneg x]

theorem cos_two_mul_near_zero_lower {x : ℝ} (hx : |x| ≤ 1 / 8) :
    (31 / 32 : ℝ) ≤ Real.cos (2 * x) := by
  have hleft := neg_le_abs x
  have hright := le_abs_self x
  have hl : 0 ≤ (1 / 8 : ℝ) + x := by linarith
  have hu : 0 ≤ (1 / 8 : ℝ) - x := by linarith
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := 2 * x), mul_nonneg hl hu]

theorem sin_eighth_lower : (777 / 50000 : ℝ) < (Real.sin (1 / 8))^2 := by
  have ht := Real.sin_gt_sub_cube (x := (1 / 8 : ℝ)) (by norm_num)
  have hp : 0 ≤ (1 / 8 : ℝ) - (1 / 8 : ℝ)^3 / 6 := by norm_num
  have h := pow_lt_pow_left₀ ht hp (show (2 : ℕ) ≠ 0 by decide)
  norm_num at h ⊢
  linarith

theorem sin_sq_midrange_lower {x : ℝ} (hl : (1 / 8 : ℝ) ≤ |x|)
    (hu : |x| ≤ Real.pi / 2 + 1 / 8) :
    (777 / 50000 : ℝ) < (Real.sin x)^2 := by
  have hp : (1 / 8 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hxπ : |x| ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hsin : Real.sin (1 / 8) ≤ Real.sin |x| := by
    by_cases h : |x| ≤ Real.pi / 2
    · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hp⟩
        ⟨by linarith [abs_nonneg x, Real.pi_pos], h⟩ hl
    · rw [← Real.sin_pi_sub |x|]
      apply Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], hp⟩ ⟨by linarith [Real.pi_pos], by linarith⟩
      linarith [Real.pi_gt_three]
  have hp0 : 0 ≤ Real.sin (1 / 8 : ℝ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have h := pow_le_pow_left₀ hp0 hsin 2
  have hrewrite : (Real.sin |x|)^2 = (Real.sin x)^2 := by
    rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi hxπ, sq_abs]
  rw [hrewrite] at h
  exact sin_eighth_lower.trans_le h

theorem cos_sq_midrange_lower {x : ℝ} (hl : (1 / 8 : ℝ) ≤ |x|)
    (hu : |x| ≤ Real.pi / 2 - 1 / 8) :
    (777 / 50000 : ℝ) < (Real.cos x)^2 := by
  have hnon : 0 ≤ Real.pi / 2 - |x| := by linarith
  have h := sin_sq_midrange_lower (x := Real.pi / 2 - |x|)
    (by rw [abs_of_nonneg hnon]; linarith)
    (by rw [abs_of_nonneg hnon]; linarith [abs_nonneg x])
  rwa [Real.sin_pi_div_two_sub, Real.cos_abs] at h

/-- A small angle with a small phase sum: for `|a| ≤ 1/8`, `z ≤ n/4` and `v₂ ≤ 4α₀² a² z`,
`-α₀ (cos(2a) z + n sin²a) + v₂ ≤ -α₀ z - n a² / 250`. -/
theorem small_angle_low_bound {n z a v2 : ℝ} (hn : 0 ≤ n) (hz : z ≤ n / 4)
    (ha : |a| ≤ 1 / 8)
    (hv : v2 ≤ 4 * alphaZero^2 * a^2 * z) :
    -alphaZero * (Real.cos (2 * a) * z + n * (Real.sin a)^2) + v2 ≤
      -alphaZero * z - (1 / 250 : ℝ) * n * a^2 := by
  have hza : n / 2 ≤ n - 2 * z := by linarith
  have hsq := sin_sq_near_zero_lower ha
  have hs : (n / 2) * ((497 / 500 : ℝ) * a^2) ≤ (n - 2 * z) * (Real.sin a)^2 := by
    exact mul_le_mul hza hsq (by positivity) (by linarith)
  have htilt1 : v2 ≤ alphaZero^2 * n * a^2 := by
    calc
      v2 ≤ 4 * alphaZero^2 * a^2 * z := hv
      _ ≤ 4 * alphaZero^2 * a^2 * (n / 4) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by ring
  rw [Real.cos_two_mul_eq_one_sub]
  unfold alphaZero at *
  nlinarith [mul_nonneg hn (sq_nonneg a)]

/-- A small angle with a large phase sum: for `|a| ≤ 1/8`, `z ≥ n/4` and `v₂ ≤ α₀² n / 16`,
`-α₀ (cos(2a) z + n sin²a) + v₂ ≤ -3n / 1250`. -/
theorem small_angle_high_bound {n z a v2 : ℝ} (hn : 0 ≤ n) (hz : n / 4 ≤ z)
    (ha : |a| ≤ 1 / 8) (hv : v2 ≤ alphaZero^2 / 16 * n) :
    -alphaZero * (Real.cos (2 * a) * z + n * (Real.sin a)^2) + v2 ≤
      -(3 / 1250 : ℝ) * n := by
  have hc := cos_two_mul_near_zero_lower ha
  have hp : (31 / 32 : ℝ) * (n / 4) ≤ Real.cos (2 * a) * z := by
    exact mul_le_mul hc hz (by positivity) (by linarith)
  unfold alphaZero at *
  nlinarith [mul_nonneg hn (sq_nonneg (Real.sin a))]

/-- A moderate angle: for `1/8 ≤ |a| ≤ π/2 - 1/8`, `0 ≤ z ≤ n` and `v₂ ≤ α₀² n / 4`,
`-α₀ (cos(2a) z + n sin²a) + v₂ ≤ -13n / 100000`, whatever the phase sum `z`. -/
theorem moderate_angle_bound {n z a v2 : ℝ} (hz : 0 ≤ z) (hzn : z ≤ n)
    (hal : (1 / 8 : ℝ) ≤ |a|) (hau : |a| ≤ Real.pi / 2 - 1 / 8)
    (hv : v2 ≤ alphaZero^2 / 4 * n) :
    -alphaZero * (Real.cos (2 * a) * z + n * (Real.sin a)^2) + v2 ≤
      -(13 / 100000 : ℝ) * n := by
  have hs := sin_sq_midrange_lower hal (by linarith : |a| ≤ Real.pi / 2 + 1 / 8)
  have hc := cos_sq_midrange_lower hal hau
  have h1 := mul_le_mul_of_nonneg_left hs.le (sub_nonneg.mpr hzn)
  have h2 := mul_le_mul_of_nonneg_left hc.le hz
  rw [Real.cos_two_mul']
  unfold alphaZero at *
  nlinarith

/-- `sin²(x + s a) = cos(2a) sin²x + sin²a + (s/2) sin(2a) sin(2x)` for `s = ±1`: the change of
`sin²(c_j · θ)` when a row with entry `s` in column `j` is added. -/
theorem sin_sq_add_sign (x a : ℝ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (Real.sin (x + (s : ℝ) * a))^2 =
      Real.cos (2 * a) * (Real.sin x)^2 + (Real.sin a)^2 +
        (s : ℝ) / 2 * Real.sin (2 * a) * Real.sin (2 * x) := by
  have hprod : ((Real.sin x)^2 + (Real.cos x)^2) * (Real.sin a)^2 =
      (Real.sin a)^2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
  rcases hs with rfl | rfl <;>
    push_cast <;>
    simp only [one_mul, neg_mul, Real.sin_add, Real.sin_neg, Real.cos_neg,
      Real.cos_two_mul', Real.sin_two_mul] <;>
    nlinarith

end HadamardCount.PartialHadamard
