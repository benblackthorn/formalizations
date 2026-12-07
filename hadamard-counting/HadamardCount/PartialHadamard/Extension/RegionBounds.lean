/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.GoodExtension
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Steps 2 and 4 of the proof of Lemma 4.2: the numerical conditions

If `1 ≤ k`, `3 ≤ n` and `k log n ≤ n / 10^19`, the ball of radius `300 √(k/n)` lies in the
unit ball. Under the same conditions, the major-region estimate satisfies
`1/90000 + 2n e^(-π² n / (32k)) ≤ 1/2` (`major_bound_small_height`).

If `1 ≤ k ≤ n`, `n ≥ 32000` and `k log n ≤ n / 6000`, the sum of the two terms in the
outer-region bound, before multiplication by `e^(‖v‖²)`, is at most
`(2π/n)^(k/2) e^(-k²/(2n)) / 100` (`outer_bound_small_height`).
-/

public section

namespace HadamardCount.PartialHadamard

/-- `log n ≥ 1` for `n ≥ 3`. -/
theorem log_ge_one_of_large {n : ℕ} (hn : 3≤n) : 1≤Real.log (n:ℝ) := by
  have hn' : (3:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  rw [← Real.exp_le_exp, Real.exp_log (by positivity : 0<(n:ℝ))]
  linarith [Real.exp_one_lt_d9]

/-- For `k ≥ 1`, `n ≥ 3` and `k log n ≤ n / 10^19`: `300² k / n ≤ 1` and
`1/90000 + 2n e^(-π² n / (32k)) ≤ 1/2`. -/
theorem major_bound_small_height {k n : ℕ} (hk : 0<k) (hn : 3≤n)
    (hAspect : (k:ℝ)*Real.log (n:ℝ) ≤ (n:ℝ)/10^19) :
    (300*Real.sqrt ((k:ℝ)/(n:ℝ)))^2 ≤ 1 ∧
    (1:ℝ)/90000+2*(n:ℝ)*Real.exp (-Real.pi^2*(n:ℝ)/(32*(k:ℝ))) ≤ 1/2 := by
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hk' : (0:ℝ)<(k:ℝ) := by exact_mod_cast hk
  have hln := log_ge_one_of_large hn
  have hK : (k:ℝ) ≤ (n:ℝ)/10^19 := by
    linarith [mul_le_mul_of_nonneg_left hln hk'.le]
  constructor
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn').2
    nlinarith
  · have hπ : (9:ℝ)≤Real.pi^2 := by
      have h := mul_pos Real.pi_pos (sub_pos.mpr Real.pi_gt_three)
      nlinarith [Real.pi_gt_three, h]
    have harg : -Real.pi^2*(n:ℝ)/(32*(k:ℝ)) ≤ -4*Real.log (n:ℝ) := by
      apply (div_le_iff₀ (by positivity : 0<32*(k:ℝ))).2
      nlinarith [mul_le_mul_of_nonneg_right hπ hn'.le]
    have ht := Real.exp_le_exp.mpr harg
    have hE : Real.exp (-4*Real.log (n:ℝ)) = ((n:ℝ)^4)⁻¹ := by
      rw [show -4*Real.log (n:ℝ) = -((4:ℕ)*Real.log (n:ℝ)) by ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn']
    rw [hE] at ht
    have hB := mul_le_mul_of_nonneg_left ht (show 0≤2*(n:ℝ) by positivity)
    have hN : (3:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    have hQ : 0<(n:ℝ)^4 := pow_pos hn' _
    have hQ' : (n:ℝ)^4 ≥ 27*(n:ℝ) := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) hN 3
      nlinarith [mul_le_mul_of_nonneg_right hh hn'.le]
    have hb2 : 2*(n:ℝ)*((n:ℝ)^4)⁻¹ ≤ 2/27 := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ hQ).2
      linarith
    linarith [hB.trans hb2]

private theorem exp_neg_eight_le_twoHundredth :
    Real.exp (-8) ≤ (1:ℝ)/200 := by
  rw [Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos 8)).2
  have hE : 256≤Real.exp 8 := by
    rw [show (8:ℝ)=((8:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    exact (show (256:ℝ)=(2:ℝ)^8 by norm_num) ▸
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 8
  linarith

private theorem log_twoThousand_le_eight : Real.log 2000≤8 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0:ℝ)<2000),
    show (8:ℝ)=((8:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
  exact (by norm_num : (2000:ℝ)≤(27/10:ℝ)^8).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 8)

private theorem outer_small_gaussian_arithmetic {k n : ℕ}
    (hk : 0<k) (hn : 0<n) (hkn : k≤n) :
    Real.exp (-(45:ℝ)*(k:ℝ)/2)*(4000*Real.pi/(n:ℝ))^((k:ℝ)/2) ≤
      ((2*Real.pi/(n:ℝ))^((k:ℝ)/2)*Real.exp (-(k:ℝ)^2/(2*(n:ℝ))))/200 := by
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hk' : (1:ℝ)≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have hkn' : (k:ℝ)≤(n:ℝ) := by exact_mod_cast hkn
  have hBase : 0<2*Real.pi/(n:ℝ) := by positivity
  rw [show 4000*Real.pi/(n:ℝ)=2000*(2*Real.pi/(n:ℝ)) by ring,
    Real.mul_rpow (by norm_num) hBase.le]
  have hP : (2000:ℝ)^((k:ℝ)/2) ≤ Real.exp (4*(k:ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2000)]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right log_twoThousand_le_eight (by positivity : 0≤(k:ℝ)/2)]
  have hExp : Real.exp (-(45:ℝ)*(k:ℝ)/2)*Real.exp (4*(k:ℝ)) ≤
      Real.exp (-(k:ℝ)^2/(2*(n:ℝ)))/200 := by
    rw [← Real.exp_add, show -(45:ℝ)*(k:ℝ)/2+4*(k:ℝ) = -18*(k:ℝ)-(k:ℝ)/2 by ring,
      sub_eq_add_neg, Real.exp_add]
    have he : Real.exp (-18*(k:ℝ))≤(1:ℝ)/200 :=
      (Real.exp_le_exp.mpr (by linarith : -18*(k:ℝ)≤ -8)).trans exp_neg_eight_le_twoHundredth
    have ha : Real.exp (-(k:ℝ)/2) ≤ Real.exp (-(k:ℝ)^2/(2*(n:ℝ))) := by
      apply Real.exp_le_exp.mpr
      apply (le_div_iff₀ (by positivity : 0<2*(n:ℝ))).2
      nlinarith [mul_le_mul_of_nonneg_right hkn' (by positivity : 0≤(k:ℝ))]
    rw [div_eq_mul_inv]
    simpa [mul_comm, div_eq_mul_inv] using mul_le_mul he ha (Real.exp_nonneg _) (by norm_num)
  calc
    _ ≤ (Real.exp (-(45:ℝ)*(k:ℝ)/2)*Real.exp (4*(k:ℝ)))*
        (2*Real.pi/(n:ℝ))^((k:ℝ)/2) := by
      rw [mul_assoc]
      gcongr
    _ ≤ _ := by
      rw [show (2*Real.pi/(n:ℝ))^((k:ℝ)/2)*Real.exp (-(k:ℝ)^2/(2*(n:ℝ)))/200 =
        (Real.exp (-(k:ℝ)^2/(2*(n:ℝ)))/200)*(2*Real.pi/(n:ℝ))^((k:ℝ)/2) by ring]
      exact mul_le_mul_of_nonneg_right hExp (by positivity)

private theorem outer_large_box_arithmetic {k n : ℕ}
    (hn : 32000≤n) (hkn : k≤n)
    (hAspect : (k:ℝ)*Real.log (n:ℝ) ≤ (n:ℝ)/6000) :
    Real.pi^k*Real.exp (-(n:ℝ)/2000) ≤
      ((2*Real.pi/(n:ℝ))^((k:ℝ)/2)*Real.exp (-(k:ℝ)^2/(2*(n:ℝ))))/200 := by
  have hnReal : (32000:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hn' : (0:ℝ)<(n:ℝ) := by linarith
  have hkn' : (k:ℝ)≤(n:ℝ) := by exact_mod_cast hkn
  have hln := log_ge_one_of_large (show 3≤n by omega)
  have hBase : 0<2*Real.pi/(n:ℝ) := by positivity
  have hp :
      Real.pi^k = (2*Real.pi/(n:ℝ))^((k:ℝ)/2)*(Real.pi*(n:ℝ)/2)^((k:ℝ)/2) := by
    rw [← Real.mul_rpow hBase.le (by positivity),
      show (2*Real.pi/(n:ℝ))*(Real.pi*(n:ℝ)/2) = Real.pi^2 by field_simp [hn'.ne']]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast Real.pi 2,
      ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    push_cast
    ring
  rw [hp, mul_assoc]
  conv_rhs => rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hBase.le _)
  have hPl : Real.log (Real.pi*(n:ℝ)/2) ≤ 1+Real.log (n:ℝ) := by
    rw [show Real.pi*(n:ℝ)/2=Real.pi/2*(n:ℝ) by ring,
      Real.log_mul (by positivity) hn'.ne']
    have hPi : Real.log (Real.pi/2) ≤ 1 := by
      rw [← Real.exp_le_exp, Real.exp_log (by positivity : 0<Real.pi/2)]
      linarith [Real.pi_lt_four, Real.exp_one_gt_d9]
    linarith
  rw [Real.rpow_def_of_pos (by positivity : 0<Real.pi*(n:ℝ)/2), ← Real.exp_add]
  have hf :
      Real.log (Real.pi*(n:ℝ)/2)*((k:ℝ)/2)-(n:ℝ)/2000 ≤
        -(n:ℝ)/4000-(k:ℝ)^2/(2*(n:ℝ)) := by
    have hF := mul_le_mul_of_nonneg_right hPl (show 0≤(k:ℝ)/2 by positivity)
    have hK : (k:ℝ)^2/(2*(n:ℝ)) ≤ (k:ℝ)/2 := by
      apply (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).2
      nlinarith [mul_le_mul_of_nonneg_right hkn' (by positivity : 0≤(k:ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left hln (by positivity : 0≤(k:ℝ))]
  calc
    _ ≤ Real.exp (-(n:ℝ)/4000 + -(k:ℝ)^2/(2*(n:ℝ))) :=
      Real.exp_le_exp.mpr (by simpa only [sub_eq_add_neg, neg_div] using hf)
    _ = Real.exp (-(n:ℝ)/4000)*Real.exp (-(k:ℝ)^2/(2*(n:ℝ))) := Real.exp_add _ _
    _ ≤ ((1:ℝ)/200)*Real.exp (-(k:ℝ)^2/(2*(n:ℝ))) :=
      mul_le_mul_of_nonneg_right
        ((Real.exp_le_exp.mpr (by
          linarith : -(n:ℝ)/4000≤ -8)).trans exp_neg_eight_le_twoHundredth)
        (Real.exp_nonneg _)
    _ = _ := by ring

/-- For `1 ≤ k ≤ n`, `n ≥ 32000` and `k log n ≤ n / 6000`,
`e^(-45k/2) (4000π/n)^(k/2) + π^k e^(-n/2000) ≤ (2π/n)^(k/2) e^(-k²/(2n)) / 100`. -/
theorem outer_bound_small_height {k n : ℕ} (hk : 0<k) (hn : 32000≤n)
    (hkn : k≤n) (hAspect : (k:ℝ)*Real.log (n:ℝ) ≤ (n:ℝ)/6000) :
    Real.exp (-(45:ℝ)*(k:ℝ)/2)*(4000*Real.pi/(n:ℝ))^((k:ℝ)/2) +
      Real.pi^k*Real.exp (-(n:ℝ)/2000) ≤
        ((2*Real.pi/(n:ℝ))^((k:ℝ)/2)*Real.exp (-(k:ℝ)^2/(2*(n:ℝ))))/100 := by
  have hSmall := outer_small_gaussian_arithmetic hk (show 0<n by omega) hkn
  have hLarge := outer_large_box_arithmetic hn hkn hAspect
  linarith

end HadamardCount.PartialHadamard
