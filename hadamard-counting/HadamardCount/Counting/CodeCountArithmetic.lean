/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar bounds for the code counts

Take `L = log(n + 3)`, `ℓ = log L`, `R = L²`, `w = L / 10` and `b₀ = ⌊L / (10ℓ)⌋`, as in
Step 1 of the proof of Theorem 3.3, and `σ = 10 (log n + 2)`, as in Step 2. Every large
`n` satisfies the conditions `LargeOrder n` (`eventuallyLargeOrder`); then `b₀ ≥ 2`
(`rankThreshold_bounds`), there are at most `40 n ℓ / L` anchors (`anchor_bound`), and the
number of anchor codes times the bounds of Step 2 for the remaining rows is at most
`2^{1000 n² ℓ / L}` (`large_n_arith_bound`). The row radius is `R * rowScale`: the count of
sign realizations takes `rowScale = √n`, and the count under the trace cap takes
`rowScale = n`. Finally, a bound `2^{K n² r(n)}` for large `n` and the bound `2^{n²}` give
a bound `2^{C n² r(n)}` at every order (`two_rpow_bound_all_orders`).
-/

public section

namespace HadamardCount.CodeCountArithmetic
open Real
open scoped Real

/-- The projection bound for one anchor code in Step 2 of Theorem 3.3,
when every row has norm at most `rowRadius`. -/
@[expose] noncomputable def anchorProjectionFactor (n b₀ : ℕ) (R w rowRadius : ℝ) : ℝ :=
  let σ := 10 * (Real.log (n : ℝ) + 2)
  let B := (2 * Real.sqrt (b₀ : ℝ)) ^ b₀ * Real.exp w
  let C_ball := (3 / 2 : ℝ) * Real.exp (Real.pi * σ ^ 2 * B ^ 2)
  let N_row := Nat.ceil (R * rowRadius) + 1
  (3 / 2 : ℝ) ^ n * Real.exp (Real.pi * σ ^ 2 * (n : ℝ) ^ 2 / R ^ 2) *
    ((b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀) ^ n

/-- The projection bound is nonnegative. -/
theorem anchorProjectionFactor_nonneg (n b₀ : ℕ) (R w rowRadius : ℝ) :
    0 ≤ anchorProjectionFactor n b₀ R w rowRadius := by
  unfold anchorProjectionFactor
  positivity

private theorem large_n_arith_core {n b₀ S : ℕ} {L ℓ σ B C_ball rowScale : ℝ}
    (hrow_nonneg : 0 ≤ rowScale) (hrow_le : rowScale ≤ (n : ℝ))
    (hn_ge : 1000 ≤ n)
    (hL_ge : 1000 ≤ L)
    (hℓ_ge : 1000 ≤ ℓ)
    (hL_rpow : L ≤ ((n : ℝ) + 3) ^ (1 / 12 : ℝ))
    (hL_log : Real.log ((n : ℝ) + 3) = L)
    (hℓ_log : Real.log L = ℓ)
    (hσ_nonneg : 0 ≤ σ)
    (hσ_le : σ ≤ 11 * L)
    (hb₀_ge : 2 ≤ b₀)
    (hb₀_real_le : (b₀ : ℝ) ≤ L / (10 * ℓ))
    (hS_le : (S : ℝ) ≤ 40 * (n : ℝ) * ℓ / L)
    (hB_eq : B = (2 * Real.sqrt (b₀ : ℝ)) ^ b₀ * Real.exp (L / 10))
    (hC_ball_eq : C_ball = (3 / 2 : ℝ) * Real.exp (Real.pi * σ ^ 2 * B ^ 2)) :
    let R := L ^ 2
    let N_row := Nat.ceil (R * rowScale) + 1
    (S + 1 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n) ^ S *
      ((3 / 2 : ℝ) ^ n * Real.exp (Real.pi * σ ^ 2 * (n : ℝ) ^ 2 / R ^ 2) *
        ((b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀) ^ n) ≤
      (2 : ℝ) ^ (1000 * (n : ℝ) ^ 2 * ℓ / L) := by
  dsimp only
  have hL_pos : 0 < L := by linarith only [hL_ge]
  have hℓ_pos : 0 < ℓ := by linarith only [hℓ_ge]
  have hn_real : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hnp3_pos : (0 : ℝ) < (n : ℝ) + 3 := by linarith only [hn_real]
  have hB_nonneg : 0 ≤ B := by
    rw [hB_eq]
    positivity
  have hC_nonneg : 0 ≤ C_ball := by
    rw [hC_ball_eq]
    positivity
  have hb₀_le_L : (b₀ : ℝ) ≤ L := by
    have h10 : (1 : ℝ) ≤ 10 * ℓ := by linarith only [hℓ_ge]
    exact le_trans hb₀_real_le (div_le_self hL_pos.le h10)
  have hL_rpow_cube : L ^ 3 ≤ ((n : ℝ) + 3) ^ (1 / 4 : ℝ) := by
    calc
      L ^ 3 ≤ (((n : ℝ) + 3) ^ (1 / 12 : ℝ)) ^ 3 := pow_le_pow_left₀ hL_pos.le hL_rpow 3
      _ = ((n : ℝ) + 3) ^ ((1 / 12 : ℝ) * 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnp3_pos.le]
          norm_num
      _ = ((n : ℝ) + 3) ^ (1 / 4 : ℝ) := by norm_num
  have hL_cubed_le_n : L ^ 3 ≤ (n : ℝ) := by
    have hp4 : (((n : ℝ) + 3) ^ (1 / 4 : ℝ)) ^ 4 = (n : ℝ) + 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnp3_pos.le]
      norm_num
    have hn2 : 1000 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_real]
    have hn4 : (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
    have hhalf4 : (n : ℝ) + 3 < (n : ℝ) ^ 4 := by nlinarith only [hn_real, hn2, hn4]
    have hlt4 : ((n : ℝ) + 3) ^ (1 / 4 : ℝ) < (n : ℝ) := by
      by_contra hle
      have hp := pow_le_pow_left₀ (by linarith only [hn_real]) (not_lt.mp hle) 4
      linarith only [hp, hp4, hhalf4]
    linarith only [hL_rpow_cube, hlt4]
  have hL1 : 1 ≤ L := by linarith only [hL_ge]
  have hn_le_nlog : (n : ℝ) ≤ (n : ℝ) * ℓ := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ ℓ by linarith only [hℓ_ge])
      (Nat.cast_nonneg n)
  have hL_le_n : L ≤ (n : ℝ) := by
    have h1 : L ≤ L ^ 3 := by
      calc L = L * 1 * 1 := by ring
        _ ≤ L * L * L := mul_le_mul (mul_le_mul_of_nonneg_left hL1 hL_pos.le) hL1 (by positivity)
          (by positivity)
        _ = L ^ 3 := by ring
    exact le_trans h1 hL_cubed_le_n
  let N_row := Nat.ceil (L ^ 2 * rowScale) + 1
  have hB_le : B ≤ ((n : ℝ) + 3) ^ (1 / 5 : ℝ) := by
    have hsqrt_le : 2 * Real.sqrt (b₀ : ℝ) ≤ L := by
      have hsq : (2 * Real.sqrt (b₀ : ℝ)) ^ 2 = 4 * (b₀ : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
      have h4L : 4 * (b₀ : ℝ) ≤ L ^ 2 := by nlinarith only [hb₀_le_L, hL_ge]
      nlinarith only [hsq, h4L, Real.sqrt_nonneg (b₀ : ℝ), hL_pos]
    have hpow_le : (2 * Real.sqrt (b₀ : ℝ)) ^ b₀ ≤ L ^ b₀ :=
      pow_le_pow_left₀ (by positivity) hsqrt_le b₀
    have hLb₀_le : L ^ b₀ ≤ Real.exp (L / 10) := by
      have hL_eq : L ^ b₀ = Real.exp ((b₀ : ℝ) * ℓ) := by
        rw [← Real.rpow_natCast L b₀, Real.rpow_def_of_pos hL_pos, hℓ_log]
        congr 1
        ring
      rw [hL_eq]
      apply Real.exp_le_exp.mpr
      have hb := mul_le_mul_of_nonneg_right hb₀_real_le hℓ_pos.le
      have hsimp : L / (10 * ℓ) * ℓ = L / 10 := by field_simp [hℓ_pos.ne']
      linarith only [hb, hsimp]
    have hrpow_eq : ((n : ℝ) + 3) ^ (1 / 5 : ℝ) = Real.exp (L / 5) := by
      rw [Real.rpow_def_of_pos hnp3_pos, hL_log]
      ring_nf
    rw [hrpow_eq, hB_eq]
    calc
      (2 * Real.sqrt (b₀ : ℝ)) ^ b₀ * Real.exp (L / 10)
          ≤ Real.exp (L / 10) * Real.exp (L / 10) :=
          mul_le_mul_of_nonneg_right (le_trans hpow_le hLb₀_le) (Real.exp_pos _).le
      _ = Real.exp (L / 5) := by rw [← Real.exp_add]; ring_nf
  have hB_sq_le : B ^ 2 ≤ ((n : ℝ) + 3) ^ (2 / 5 : ℝ) := by
    calc
      B ^ 2 ≤ (((n : ℝ) + 3) ^ (1 / 5 : ℝ)) ^ 2 := pow_le_pow_left₀ hB_nonneg hB_le 2
      _ = ((n : ℝ) + 3) ^ ((1 / 5 : ℝ) * 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnp3_pos.le]
          norm_num
      _ = ((n : ℝ) + 3) ^ (2 / 5 : ℝ) := by norm_num
  have hthree_pow (m : ℕ) : (3 / 2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    have h : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    calc
      (3 / 2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h m
      _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul]; simp
  have hquot1 : (3 / 2 : ℝ) ^ n ≤ Real.exp ((n : ℝ) ^ 2 * ℓ / L) := by
    refine (hthree_pow n).trans (Real.exp_le_exp.mpr ?_)
    rw [le_div_iff₀ hL_pos]
    have hL_le_nℓ : L ≤ (n : ℝ) * ℓ := hL_le_n.trans hn_le_nlog
    have hn1 : 1 ≤ (n : ℝ) := by linarith only [hn_real]
    calc
      (n : ℝ) * L ≤ (n : ℝ) * ((n : ℝ) * ℓ) :=
        mul_le_mul_of_nonneg_left hL_le_nℓ (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ 2 * ℓ := by ring
  have hquot2 : Real.exp (Real.pi * σ ^ 2 * (n : ℝ) ^ 2 / (L ^ 2) ^ 2) ≤
      Real.exp ((n : ℝ) ^ 2 * ℓ / L) := by
    apply Real.exp_le_exp.mpr
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hmu2 : σ ^ 2 ≤ (11 * L) ^ 2 := pow_le_pow_left₀ hσ_nonneg hσ_le 2
    have hmul : Real.pi * σ ^ 2 * (n : ℝ) ^ 2 ≤ 4 * (11 * L) ^ 2 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hpi4 hmu2 (by positivity) (by norm_num)) (sq_nonneg _)
    have hmul' : Real.pi * σ ^ 2 * (n : ℝ) ^ 2 ≤ 4 * 121 * (n : ℝ) ^ 2 * L ^ 2 := by
      linarith only [hmul]
    have hnum : Real.pi * σ ^ 2 * (n : ℝ) ^ 2 / (L ^ 2) ^ 2 ≤ 4 * 121 * (n :
      ℝ) ^ 2 / L ^ 2 := by
      calc
        Real.pi * σ ^ 2 * (n : ℝ) ^ 2 / (L ^ 2) ^ 2
            ≤ 4 * 121 * (n : ℝ) ^ 2 * L ^ 2 / (L ^ 2) ^ 2 :=
              div_le_div_of_nonneg_right hmul' (by positivity)
        _ = 4 * 121 * (n : ℝ) ^ 2 / L ^ 2 := by field_simp [hL_pos.ne']
    have hLℓ : 4 * 121 ≤ L * ℓ := by nlinarith only [hL_ge, hℓ_ge]
    calc
      Real.pi * σ ^ 2 * (n : ℝ) ^ 2 / (L ^ 2) ^ 2
          ≤ 4 * 121 * (n : ℝ) ^ 2 / L ^ 2 := hnum
      _ ≤ L * ℓ * (n : ℝ) ^ 2 / L ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hLℓ (sq_nonneg _)) (by positivity)
      _ = (n : ℝ) ^ 2 * ℓ / L := by field_simp [hL_pos.ne']
  have hb₀_exp : (b₀ : ℝ) ≤ Real.exp ((n : ℝ) * ℓ / L) := by
    refine le_trans hb₀_le_L ?_
    have hL_eq : L = Real.exp ℓ := by rw [← hℓ_log, Real.exp_log hL_pos]
    conv_lhs => rw [hL_eq]
    apply Real.exp_le_exp.mpr
    have hℓ_le : ℓ * L ≤ (n : ℝ) * ℓ :=
      (mul_le_mul_of_nonneg_left hL_le_n hℓ_pos.le).trans (le_of_eq (mul_comm _ _))
    exact (le_div_iff₀ hL_pos).mpr hℓ_le
  have hC_pow : C_ball ^ b₀ ≤ Real.exp (2 * (n : ℝ) * ℓ / L) := by
    have hC_eq : C_ball ^ b₀ = (3 / 2 : ℝ) ^ b₀ *
        Real.exp ((b₀ : ℝ) * (Real.pi * σ ^ 2 * B ^ 2)) := by
      rw [hC_ball_eq, mul_pow, ← Real.rpow_natCast (Real.exp _), ← Real.exp_mul]
      ring_nf
    rw [hC_eq]
    have h32 : (3 / 2 : ℝ) ^ b₀ ≤ Real.exp ((n : ℝ) * ℓ / L) := by
      calc
        (3 / 2 : ℝ) ^ b₀ ≤ Real.exp (b₀ : ℝ) := hthree_pow b₀
        _ ≤ Real.exp ((n : ℝ) * ℓ / L) := by
            apply Real.exp_le_exp.mpr
            rw [le_div_iff₀ hL_pos]
            have h1' : (b₀ : ℝ) * L ≤ L * L := mul_le_mul_of_nonneg_right hb₀_le_L hL_pos.le
            have h2' : L * L ≤ L ^ 3 := by
              calc L * L = L * L * 1 := by ring
                _ ≤ L * L * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
                _ = L ^ 3 := by ring
            exact h1'.trans (h2'.trans (hL_cubed_le_n.trans hn_le_nlog))
    have hball' : Real.exp ((b₀ : ℝ) * (Real.pi * σ ^ 2 * B ^ 2)) ≤
        Real.exp ((n : ℝ) * ℓ / L) := by
      apply Real.exp_le_exp.mpr
      have hrpow_44 : ((n : ℝ) + 3) ^ (1 / 4 + 2 / 5 : ℝ) * L ≤ (n : ℝ) + 3 := by
        calc
          ((n : ℝ) + 3) ^ (1 / 4 + 2 / 5 : ℝ) * L
              ≤ ((n : ℝ) + 3) ^ (1 / 4 + 2 / 5 : ℝ) * ((n : ℝ) + 3) ^ (1 / 12 : ℝ) :=
                mul_le_mul_of_nonneg_left hL_rpow (Real.rpow_nonneg hnp3_pos.le _)
          _ = ((n : ℝ) + 3) ^ ((1 / 4 + 2 / 5 : ℝ) + 1 / 12) :=
                (Real.rpow_add hnp3_pos _ _).symm
          _ ≤ ((n : ℝ) + 3) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_real]) (by norm_num)
          _ = (n : ℝ) + 3 := Real.rpow_one _
      have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
      have hprod_le : (b₀ : ℝ) * (Real.pi * σ ^ 2 * B ^ 2) ≤
          L * (4 * (11 * L) ^ 2 * ((n : ℝ) + 3) ^ (2 / 5 : ℝ)) := by
        refine mul_le_mul hb₀_le_L ?_ (by positivity) hL_pos.le
        refine mul_le_mul ?_ hB_sq_le (by positivity) (by positivity)
        exact mul_le_mul hpi4 (pow_le_pow_left₀ hσ_nonneg hσ_le 2) (by positivity) (by norm_num)
      have hprod2 : L * (4 * (11 * L) ^ 2 * ((n : ℝ) + 3) ^ (2 / 5 : ℝ)) ≤
          484 * ((n : ℝ) + 3) ^ (1 / 4 + 2 / 5 : ℝ) := by
        have heq : L * (4 * (11 * L) ^ 2 * ((n : ℝ) + 3) ^ (2 / 5 : ℝ)) =
            484 * (L ^ 3 * ((n : ℝ) + 3) ^ (2 / 5 : ℝ)) := by ring
        rw [heq]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc
          L ^ 3 * ((n : ℝ) + 3) ^ (2 / 5 : ℝ)
              ≤ ((n : ℝ) + 3) ^ (1 / 4 : ℝ) * ((n : ℝ) + 3) ^ (2 / 5 : ℝ) :=
                mul_le_mul_of_nonneg_right hL_rpow_cube (Real.rpow_nonneg hnp3_pos.le _)
          _ = ((n : ℝ) + 3) ^ (1 / 4 + 2 / 5 : ℝ) := (Real.rpow_add hnp3_pos _ _).symm
      have hfinal : 484 * ((n : ℝ) + 3) ≤ (n : ℝ) * ℓ := by
        have h1' : 484 * ((n : ℝ) + 3) ≤ 1000 * (n : ℝ) := by linarith only [hn_real]
        have h2' : 1000 * (n : ℝ) ≤ (n : ℝ) * ℓ := by
          calc 1000 * (n : ℝ) = (n : ℝ) * 1000 := by ring
            _ ≤ (n : ℝ) * ℓ := mul_le_mul_of_nonneg_left hℓ_ge (Nat.cast_nonneg _)
        exact le_trans h1' h2'
      rw [le_div_iff₀ hL_pos]
      calc
        (b₀ : ℝ) * (Real.pi * σ ^ 2 * B ^ 2) * L
            ≤ (484 * ((n : ℝ) + 3) ^ (1 / 4 + 2 / 5 : ℝ)) * L :=
              mul_le_mul_of_nonneg_right (le_trans hprod_le hprod2) hL_pos.le
        _ = 484 * (((n : ℝ) + 3) ^ (1 / 4 + 2 / 5 : ℝ) * L) := by ring
        _ ≤ 484 * ((n : ℝ) + 3) := mul_le_mul_of_nonneg_left hrpow_44 (by norm_num)
        _ ≤ (n : ℝ) * ℓ := hfinal
    calc
      (3 / 2 : ℝ) ^ b₀ * Real.exp ((b₀ : ℝ) * (Real.pi * σ ^ 2 * B ^ 2))
          ≤ Real.exp ((n : ℝ) * ℓ / L) * Real.exp ((n : ℝ) * ℓ / L) :=
            mul_le_mul h32 hball' (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (2 * (n : ℝ) * ℓ / L) := by rw [← Real.exp_add]; ring_nf
  have hNrow_pow : ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀ ≤ Real.exp (3 * (n : ℝ) * ℓ / L) := by
    have hceil : (N_row : ℝ) ≤ L ^ 2 * rowScale + 2 := by
      dsimp [N_row]
      push_cast
      have hlt := Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg L) hrow_nonneg)
      linarith only [hlt]
    have hN42 : ((4 * N_row + 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 3) ^ 3 := by
      have hL_sq : L ^ 2 ≤ (n : ℝ) := by
        have hL1 : 1 ≤ L := by linarith only [hL_ge]
        have h1 : L ^ 2 ≤ L ^ 3 := by
          calc L ^ 2 = L ^ 2 * 1 := by ring
            _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hL1 (sq_nonneg _)
            _ = L ^ 3 := by ring
        exact le_trans h1 hL_cubed_le_n
      have hRsq : L ^ 2 * rowScale ≤ (n : ℝ) ^ 2 := by
        calc
          L ^ 2 * rowScale ≤ (n : ℝ) * (n : ℝ) :=
            mul_le_mul hL_sq hrow_le hrow_nonneg (Nat.cast_nonneg _)
          _ = (n : ℝ) ^ 2 := by ring
      have hexp : ((n : ℝ) + 3) ^ 3 = (n : ℝ) ^ 3 + 9 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 27 :=
        by ring
      have hn3 : 0 ≤ (n : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg n) 3
      push_cast
      linarith only [hceil, hRsq, hexp, hn3, hn_real]
    have hpos42 : (0 : ℝ) < ((4 * N_row + 2 : ℕ) : ℝ) := by positivity
    have hlog42 : Real.log ((4 * N_row + 2 : ℕ) : ℝ) ≤ 3 * L := by
      calc
        Real.log ((4 * N_row + 2 : ℕ) : ℝ) ≤ Real.log (((n : ℝ) + 3) ^ 3) :=
          Real.log_le_log hpos42 hN42
        _ = 3 * L := by rw [Real.log_pow, hL_log]; push_cast; rfl
    have hpow_eq : ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀ =
        Real.exp ((b₀ : ℝ) * Real.log ((4 * N_row + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos42, mul_comm (Real.log _)]
    rw [hpow_eq]
    apply Real.exp_le_exp.mpr
    have h1 : (b₀ : ℝ) * Real.log ((4 * N_row + 2 : ℕ) : ℝ) ≤
      (L / (10 * ℓ)) * (3 * L) :=
      mul_le_mul hb₀_real_le hlog42
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * N_row + 2))) (by positivity)
    have h2 : (L / (10 * ℓ)) * (3 * L) ≤ 3 * (n : ℝ) * ℓ / L := by
      rw [le_div_iff₀ hL_pos]
      have heq2 : (L / (10 * ℓ)) * (3 * L) * L = (3 * L ^ 3) / (10 * ℓ) := by
        field_simp [hℓ_pos.ne']
      have h3 : (3 * L ^ 3) / (10 * ℓ) ≤ 3 * L ^ 3 :=
        div_le_self (by positivity) (by linarith only [hℓ_ge])
      have h4 : 3 * L ^ 3 ≤ 3 * (n : ℝ) := by linarith only [hL_cubed_le_n]
      have h5 : 3 * (n : ℝ) ≤ 3 * (n : ℝ) * ℓ := by
        calc 3 * (n : ℝ) = (3 * (n : ℝ)) * 1 := by ring
          _ ≤ (3 * (n : ℝ)) * ℓ :=
            mul_le_mul_of_nonneg_left (by linarith only [hℓ_ge]) (by positivity)
      linarith only [heq2, h3, h4, h5]
    exact le_trans h1 h2
  have hdual_n : (((b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀) ^ n) ≤
      Real.exp (6 * ((n : ℝ) ^ 2 * ℓ / L)) := by
    have hbase_nn : 0 ≤ (b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC_nonneg _))
        (pow_nonneg (Nat.cast_nonneg _) _)
    have hbase : (b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀ ≤
        Real.exp (6 * (n : ℝ) * ℓ / L) := by
      calc
        (b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀
            ≤ Real.exp ((n : ℝ) * ℓ / L) * Real.exp (2 * (n : ℝ) * ℓ / L) *
                Real.exp (3 * (n : ℝ) * ℓ / L) :=
              mul_le_mul
                (mul_le_mul hb₀_exp hC_pow (pow_nonneg hC_nonneg _) (Real.exp_pos _).le)
                hNrow_pow (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ = Real.exp (6 * (n : ℝ) * ℓ / L) := by
              rw [← Real.exp_add, ← Real.exp_add]
              ring_nf
    calc
      (((b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀) ^ n)
          ≤ (Real.exp (6 * (n : ℝ) * ℓ / L)) ^ n :=
            pow_le_pow_left₀ hbase_nn hbase n
      _ = Real.exp (6 * ((n : ℝ) ^ 2 * ℓ / L)) := by
            rw [← Real.exp_nat_mul]
            ring_nf
  have hS1 : (S + 1 : ℝ) ≤ Real.exp (40 * ((n : ℝ) ^ 2 * ℓ / L)) := by
    refine le_trans (Real.add_one_le_exp (S : ℝ)) (Real.exp_le_exp.mpr ?_)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn_real]
    have h1_le_n : 40 * (n : ℝ) * ℓ / L ≤ 40 * ((n : ℝ) ^ 2 * ℓ / L) := by
      have hmul : 40 * (n : ℝ) * ℓ / L ≤ 40 * (n : ℝ) ^ 2 * ℓ / L := by
        refine div_le_div_of_nonneg_right ?_ hL_pos.le
        calc
          40 * (n : ℝ) * ℓ = 40 * (n : ℝ) * 1 * ℓ := by ring
          _ ≤ 40 * (n : ℝ) * (n : ℝ) * ℓ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_ge1 (by positivity))
                hℓ_pos.le
          _ = 40 * (n : ℝ) ^ 2 * ℓ := by ring
      linarith only [hmul, (by ring : 40 * ((n : ℝ) ^ 2 * ℓ / L) = 40 * (n :
        ℝ) ^ 2 * ℓ / L)]
    exact le_trans hS_le h1_le_n
  have hpow_tr : ((n : ℝ) * (2 : ℝ) ^ n) ^ S ≤ Real.exp (80 * ((n : ℝ) ^ 2 * ℓ / L)) := by
    have h2_exp : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      ring_nf
    have hn_exp : (n : ℝ) ≤ Real.exp L := by
      rw [← hL_log, Real.exp_log hnp3_pos]
      linarith only
    have hbase_le : (n : ℝ) * (2 : ℝ) ^ n ≤ Real.exp (2 * (n : ℝ)) := by
      rw [h2_exp]
      refine le_trans (mul_le_mul_of_nonneg_right hn_exp (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith only [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
      have hmul2 : (n : ℝ) * Real.log 2 ≤ (n : ℝ) := by
        calc (n : ℝ) * Real.log 2 ≤ (n : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg n)
          _ = (n : ℝ) := mul_one _
      linarith only [hL_le_n, hmul2]
    calc
      ((n : ℝ) * (2 : ℝ) ^ n) ^ S ≤ (Real.exp (2 * (n : ℝ))) ^ S :=
        pow_le_pow_left₀ (by positivity) hbase_le S
      _ = Real.exp ((S : ℝ) * (2 * (n : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (80 * ((n : ℝ) ^ 2 * ℓ / L)) := by
          apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_right hS_le (by linarith only [hn_real] :
            0 ≤ 2 * (n : ℝ))
          linarith only [hm, (by ring : 40 * (n : ℝ) * ℓ / L * (2 * (n : ℝ)) =
            80 * ((n : ℝ) ^ 2 * ℓ / L))]
  have htotal_exp : (S + 1 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n) ^ S *
      ((3 / 2 : ℝ) ^ n * Real.exp (Real.pi * σ ^ 2 * (n : ℝ) ^ 2 / (L ^ 2) ^ 2) *
        ((b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀) ^ n) ≤
      Real.exp (140 * ((n : ℝ) ^ 2 * ℓ / L)) := by
    have h1 : (S + 1 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n) ^ S ≤
        Real.exp (120 * ((n : ℝ) ^ 2 * ℓ / L)) := by
      calc
        (S + 1 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n) ^ S
            ≤ Real.exp (40 * ((n : ℝ) ^ 2 * ℓ / L)) *
                Real.exp (80 * ((n : ℝ) ^ 2 * ℓ / L)) :=
              mul_le_mul hS1 hpow_tr (by positivity) (Real.exp_pos _).le
        _ = Real.exp (120 * ((n : ℝ) ^ 2 * ℓ / L)) := by rw [← Real.exp_add]; ring_nf
    have h2 : (3 / 2 : ℝ) ^ n * Real.exp (Real.pi * σ ^ 2 * (n : ℝ) ^ 2 / (L ^ 2) ^ 2) *
        ((b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀) ^ n ≤
        Real.exp (8 * ((n : ℝ) ^ 2 * ℓ / L)) := by
      have hdual_nn : 0 ≤ ((b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) :
        ℝ) ^ b₀) ^ n :=
        pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC_nonneg _))
          (pow_nonneg (Nat.cast_nonneg _) _)) _
      calc
        (3 / 2 : ℝ) ^ n * Real.exp (Real.pi * σ ^ 2 * (n : ℝ) ^ 2 / (L ^ 2) ^ 2) *
            ((b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀) ^ n
            ≤ Real.exp ((n : ℝ) ^ 2 * ℓ / L) * Real.exp ((n : ℝ) ^ 2 * ℓ / L) *
                Real.exp (6 * ((n : ℝ) ^ 2 * ℓ / L)) :=
              mul_le_mul (mul_le_mul hquot1 hquot2 (Real.exp_pos _).le (Real.exp_pos _).le)
                hdual_n hdual_nn (by positivity)
        _ = Real.exp (8 * ((n : ℝ) ^ 2 * ℓ / L)) := by
              rw [← Real.exp_add, ← Real.exp_add]
              ring_nf
    have h2_nn : 0 ≤ (3 / 2 : ℝ) ^ n * Real.exp (Real.pi * σ ^ 2 * (n :
      ℝ) ^ 2 / (L ^ 2) ^ 2) *
        ((b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀) ^ n :=
      mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Real.exp_pos _).le)
        (pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC_nonneg _))
          (pow_nonneg (Nat.cast_nonneg _) _)) _)
    calc
      (S + 1 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n) ^ S *
          ((3 / 2 : ℝ) ^ n * Real.exp (Real.pi * σ ^ 2 * (n : ℝ) ^ 2 / (L ^ 2) ^ 2) *
            ((b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀) ^ n)
          ≤ Real.exp (120 * ((n : ℝ) ^ 2 * ℓ / L)) *
              Real.exp (8 * ((n : ℝ) ^ 2 * ℓ / L)) :=
            mul_le_mul h1 h2 h2_nn (Real.exp_pos _).le
      _ ≤ Real.exp (140 * ((n : ℝ) ^ 2 * ℓ / L)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hE0 : 0 ≤ (n : ℝ) ^ 2 * ℓ / L := by positivity
            linarith only [hE0]
  have h2_eq : (2 : ℝ) ^ (1000 * (n : ℝ) ^ 2 * ℓ / L) =
      Real.exp ((1000 * (n : ℝ) ^ 2 * ℓ / L) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
  have hlog2_lb : 140 ≤ 1000 * Real.log 2 := by
    linarith only [Real.log_two_gt_d9]
  refine le_trans htotal_exp ?_
  rw [h2_eq]
  apply Real.exp_le_exp.mpr
  have hE0 : 0 ≤ (n : ℝ) ^ 2 * ℓ / L := by positivity
  have hmul : 140 * ((n : ℝ) ^ 2 * ℓ / L) ≤
      (1000 * ((n : ℝ) ^ 2 * ℓ / L)) * Real.log 2 := by
    calc
      140 * ((n : ℝ) ^ 2 * ℓ / L) ≤ (1000 * Real.log 2) * ((n : ℝ) ^ 2 * ℓ / L) :=
        mul_le_mul_of_nonneg_right hlog2_lb hE0
      _ = (1000 * ((n : ℝ) ^ 2 * ℓ / L)) * Real.log 2 := by ring
  simpa [mul_div_assoc, mul_assoc] using hmul

/-- The largeness conditions on `n` that the single-scale count uses: `n ≥ 1000`, `L ≥ 1000`,
`ℓ ≥ 1000`, `20ℓ ≤ L` and `L ≤ (n + 3)^{1/12}`, with `L = log(n + 3)` and `ℓ = log L`. -/
@[expose] def LargeOrder (n : ℕ) : Prop :=
  1000 ≤ n ∧ 1000 ≤ Real.log ((n:ℝ)+3) ∧ 1000 ≤ Real.log (Real.log ((n:ℝ)+3)) ∧
  20*Real.log (Real.log ((n:ℝ)+3)) ≤ Real.log ((n:ℝ)+3) ∧
  Real.log ((n:ℝ)+3) ≤ ((n:ℝ)+3) ^ (1/12:ℝ)

/-- Every positive power eventually dominates a positive multiple of the logarithm. -/
theorem eventually_mul_log_le_rpow {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ x : ℝ in Filter.atTop, c * Real.log x ≤ x ^ a := by
  filter_upwards [(isLittleO_log_rpow_atTop ha).bound (inv_pos.mpr hc),
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
    abs_of_nonneg (Real.rpow_nonneg hx0 _), ← div_eq_inv_mul] at hx
  exact mul_comm (Real.log x) c ▸ (le_div_iff₀ hc).mp hx

/-- Every large `n` satisfies the largeness conditions. -/
theorem eventuallyLargeOrder : ∃ N : ℕ, ∀ n≥N, LargeOrder n := by
  have hadd : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 3) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
  have hlog_tendsto := Real.tendsto_log_atTop.comp hadd
  have hℓ_tendsto := Real.tendsto_log_atTop.comp hlog_tendsto
  have hev_log12 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ (1 / 12 : ℝ) := by
    simpa only [one_mul] using hadd.eventually
      (eventually_mul_log_le_rpow zero_lt_one (by norm_num : (0:ℝ) < 1 / 12))
  have hev_L_div : ∀ᶠ n : ℕ in Filter.atTop,
      20 * Real.log (Real.log ((n : ℝ) + 3)) ≤ Real.log ((n : ℝ) + 3) := by
    simpa only [Real.rpow_one, Function.comp_apply] using hlog_tendsto.eventually
      (eventually_mul_log_le_rpow (by norm_num : (0:ℝ) < 20) zero_lt_one)
  have hev_n : ∀ᶠ n : ℕ in Filter.atTop, 1000 ≤ n := Filter.eventually_ge_atTop 1000
  have hev_L : ∀ᶠ n : ℕ in Filter.atTop, 1000 ≤ Real.log ((n : ℝ) + 3) :=
    hlog_tendsto.eventually (Filter.eventually_ge_atTop 1000)
  have hev_ℓ : ∀ᶠ n : ℕ in Filter.atTop, 1000 ≤ Real.log (Real.log ((n : ℝ) + 3)) :=
    hℓ_tendsto.eventually (Filter.eventually_ge_atTop 1000)
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop,
      1000 ≤ n ∧ 1000 ≤ Real.log ((n : ℝ) + 3) ∧
        1000 ≤ Real.log (Real.log ((n : ℝ) + 3)) ∧
        20 * Real.log (Real.log ((n : ℝ) + 3)) ≤ Real.log ((n : ℝ) + 3) ∧
        Real.log ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ (1 / 12 : ℝ) :=
    hev_n.and (hev_L.and (hev_ℓ.and (hev_L_div.and hev_log12)))
  rw [Filter.eventually_atTop] at hev_all
  rcases hev_all with ⟨N₁, hN₁⟩
  exact ⟨N₁,hN₁⟩

/-- With `L = log(n + 3)` and `ℓ = log L`, if `ℓ ≥ 1000` and `20ℓ ≤ L`, then the rank
threshold `b₀ = ⌊L / (10ℓ)⌋` of Step 1 of the proof of Theorem 3.3 satisfies `b₀ ≥ 2` and
`L / (20ℓ) ≤ b₀ ≤ L / (10ℓ)`. -/
theorem rankThreshold_bounds {n b₀ : ℕ}
    (hℓ_ge : 1000 ≤ Real.log (Real.log ((n : ℝ) + 3)))
    (hL_div : 20 * Real.log (Real.log ((n : ℝ) + 3)) ≤ Real.log ((n : ℝ) + 3))
    (hb₀_def : b₀ = Nat.floor (Real.log ((n : ℝ) + 3) /
      (10 * Real.log (Real.log ((n : ℝ) + 3))))) :
    2 ≤ b₀ ∧
      Real.log ((n : ℝ) + 3) / (20 * Real.log (Real.log ((n : ℝ) + 3))) ≤ (b₀ : ℝ) ∧
      (b₀ : ℝ) ≤ Real.log ((n : ℝ) + 3) / (10 * Real.log (Real.log ((n : ℝ) + 3))) := by
  let L := Real.log ((n : ℝ) + 3)
  let ℓ := Real.log L
  have hL_pos : 0 < L := by linarith
  have hℓ_pos : 0 < ℓ := by linarith
  have h2 : 2 ≤ L / (10 * ℓ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hb₀_def]
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  · have hfl : L / (10 * ℓ) - 1 < (b₀ : ℝ) := by
      rw [hb₀_def]
      exact Nat.sub_one_lt_floor _
    have hhalf : L / (20 * ℓ) = (L / (10 * ℓ)) / 2 := by ring
    change L / (20 * ℓ) ≤ (b₀ : ℝ)
    linarith
  · rw [hb₀_def]
    exact Nat.floor_le (div_nonneg hL_pos.le (by positivity))

/-- For large `n`, the bound `n / b₀ + ⌊n log R / w⌋` on the number of anchors is at most
`40 n ℓ / L`, where `R = L²` and `w = L / 10`. -/
theorem anchor_bound {n : ℕ} {b₀ S : ℕ}
    (hL_ge : 1000 ≤ Real.log ((n : ℝ) + 3))
    (hℓ_ge : 1000 ≤ Real.log (Real.log ((n : ℝ) + 3)))
    (hL_div : 20 * Real.log (Real.log ((n : ℝ) + 3)) ≤ Real.log ((n : ℝ) + 3))
    (hb₀_def : b₀ = Nat.floor (Real.log ((n : ℝ) + 3) /
      (10 * Real.log (Real.log ((n : ℝ) + 3)))))
    (hS_def : S = n / b₀ + Nat.floor ((n : ℝ) * Real.log ((Real.log ((n : ℝ) + 3)) ^ 2) /
      (Real.log ((n : ℝ) + 3) / 10))) :
    (S:ℝ) ≤ 40*(n:ℝ)*Real.log (Real.log ((n:ℝ)+3))/Real.log ((n:ℝ)+3) := by
  let L := Real.log ((n : ℝ) + 3)
  let ℓ := Real.log L
  have hL_pos : 0 < L := by linarith
  have hℓ_pos : 0 < ℓ := by linarith
  obtain ⟨hb₀_ge, hb₀_real_ge, -⟩ := rankThreshold_bounds hℓ_ge hL_div hb₀_def
  have hb₀_pos : 1 ≤ b₀ := le_trans (by norm_num) hb₀_ge
  change (S : ℝ) ≤ 40 * (n : ℝ) * ℓ / L
  have hdiv1 : ((n / b₀ : ℕ) : ℝ) ≤ (n : ℝ) / (b₀ : ℝ) := by
    have hmul_r : ((n / b₀ : ℕ) : ℝ) * (b₀ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n b₀
    exact (le_div_iff₀ (by exact_mod_cast hb₀_pos)).mpr hmul_r
  have hdiv1' : (n : ℝ) / (b₀ : ℝ) ≤ 20 * (n : ℝ) * ℓ / L := by
    rw [div_le_div_iff₀ (by exact_mod_cast hb₀_pos) hL_pos]
    have hb := mul_le_mul_of_nonneg_left hb₀_real_ge (by positivity :
      0 ≤ 20 * (n : ℝ) * ℓ)
    have hsimp : 20 * (n : ℝ) * ℓ * (L / (20 * ℓ)) = (n : ℝ) * L := by
      field_simp [hℓ_pos.ne']
    linarith
  have hdiv2 : ((Nat.floor ((n : ℝ) * Real.log (L ^ 2) / (L / 10)) : ℕ) : ℝ) ≤
      (n : ℝ) * Real.log (L ^ 2) / (L / 10) :=
    Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by nlinarith))) (by linarith))
  have hdiv2' : (n : ℝ) * Real.log (L ^ 2) / (L / 10) = 20 * (n : ℝ) * ℓ / L := by
    rw [Real.log_pow]
    push_cast
    field_simp [hL_pos.ne']
    ring
  calc
    (S : ℝ) = ((n / b₀ : ℕ) : ℝ) +
        ((Nat.floor ((n : ℝ) * Real.log (L ^ 2) / (L / 10)) : ℕ) : ℝ) := by
      rw [hS_def]
      push_cast
      rfl
    _ ≤ 20 * (n : ℝ) * ℓ / L + 20 * (n : ℝ) * ℓ / L :=
      add_le_add (le_trans hdiv1 hdiv1') (le_trans hdiv2 hdiv2'.le)
    _ = 40 * (n : ℝ) * ℓ / L := by ring

/-- A large-order bound with a positive rate extends to every order from `m` onward
when each order has a finite upper bound. -/
theorem bound_all_orders {X : ℕ → Type*} (rate : ℕ → ℝ) (m : ℕ)
    (hpos : ∀ n ≥ m, 0 < rate n) (f : (n : ℕ) → X n → ℝ)
    (ok : (n : ℕ) → X n → Prop) (ceiling : ℕ → ℝ)
    (hceiling : ∀ n x, ok n x → f n x ≤ ceiling n)
    (N : ℕ) (C : ℝ) (hC : 0 < C)
    (large : ∀ n ≥ N, ∀ x, ok n x → f n x ≤ C * rate n) :
    ∃ A : ℝ, 0 < A ∧ ∀ n ≥ m, ∀ x, ok n x → f n x ≤ A * rate n := by
  let b := fun n => max 0 (ceiling n / rate n)
  let A := C + ∑ i ∈ Finset.range N, b i
  have hsum : 0 ≤ ∑ i ∈ Finset.range N, b i :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hCA : C ≤ A := le_add_of_nonneg_right hsum
  refine ⟨A, hC.trans_le hCA, fun n hn x hx => ?_⟩
  have hr := hpos n hn
  by_cases h : N ≤ n
  · exact (large n h x hx).trans (mul_le_mul_of_nonneg_right hCA hr.le)
  · have hb := Finset.single_le_sum (s := Finset.range N) (f := b)
      (fun _ _ => le_max_left _ _) (Finset.mem_range.mpr (Nat.lt_of_not_ge h))
    have hratio : ceiling n / rate n ≤ A := by
      have := (le_max_right 0 (ceiling n / rate n)).trans hb
      dsimp [A]
      linarith
    exact (hceiling n x hx).trans ((div_le_iff₀ hr).mp hratio)

/-- A bound `2^{K n² r(n)}` for large orders, with `r(n) > 0`, extends to every
order with a larger constant when the count is at most `2^{n²}` at each order. -/
theorem two_rpow_bound_all_orders {X : ℕ → Type*} (f : (n : ℕ) → X n → ℝ) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (htriv : ∀ n x, f n x ≤ (2 : ℝ) ^ (n * n))
    {K : ℝ} (hK : 0 < K) {N₀ : ℕ}
    (hlarge : ∀ n, N₀ ≤ n → ∀ x, f n x ≤ (2 : ℝ) ^ (K * (n : ℝ) ^ 2 * r n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x, f n x ≤ (2 : ℝ) ^ (C * (n : ℝ) ^ 2 * r n) := by
  have hlog {y e : ℝ} (he : 0 ≤ e) (hy : y ≤ (2 : ℝ) ^ e) :
      Real.log (max 1 y) ≤ e * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_le (Real.one_le_rpow (by norm_num) he) hy)
  let rate := fun n : ℕ => (n : ℝ) ^ 2 * r n * Real.log 2
  have hrate (n : ℕ) (hn : 1 ≤ n) : 0 < rate n := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast ((show 0 < n by omega))
    dsimp [rate]
    exact mul_pos (mul_pos (pow_pos hn' _) (hr n)) (Real.log_pos (by norm_num))
  have hceiling (n : ℕ) (x : X n) : Real.log (max 1 (f n x)) ≤ (n : ℝ) ^ 2 * Real.log 2 := by
    apply hlog (sq_nonneg _)
    rw [show (n : ℝ) ^ 2 = ((n * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact htriv n x
  obtain ⟨C, hC, h⟩ := bound_all_orders rate 1 hrate
    (fun n x => Real.log (max 1 (f n x))) (fun _ _ => True)
    (fun n => (n : ℝ) ^ 2 * Real.log 2) (fun n x _ => hceiling n x) N₀ K hK
    (fun n hn x _ => by
      have he := mul_nonneg (mul_nonneg hK.le (sq_nonneg (n : ℝ))) (hr n).le
      simpa only [rate, mul_assoc] using hlog he (hlarge n hn x))
  refine ⟨C, hC, fun n x => ?_⟩
  by_cases hn : n = 0
  · subst n
    simpa using htriv 0 x
  · have h' := h n (by omega) x trivial
    have hp : 0 < (2 : ℝ) ^ (C * (n : ℝ) ^ 2 * r n) := Real.rpow_pos_of_pos (by norm_num) _
    apply (le_max_right 1 (f n x)).trans
    apply (Real.log_le_log_iff (zero_lt_one.trans_le (le_max_left _ _)) hp).mp
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    simpa only [rate, mul_assoc] using h'

/-- Set `L = log(n + 3)`, `ℓ = log L`, `R = L²` and `w = L / 10`. The rank threshold is
`b₀ = ⌊L / (10ℓ)⌋` and the anchor cap is `S = ⌊n / b₀⌋ + ⌊n log R / w⌋`.
Assume `n ≥ 1000`, `L ≥ 1000`, `ℓ ≥ 1000`, `20ℓ ≤ L` and `L ≤ (n + 3)^{1/12}`.
For a row scale between `0` and `n`, the anchor code count times the bounds for the
remaining rows is at most `2^{1000 n² ℓ / L}`. -/
theorem large_n_arith_bound {n : ℕ} {b₀ S : ℕ} (rowScale : ℝ)
    (hrow_nonneg : 0 ≤ rowScale) (hrow_le : rowScale ≤ (n : ℝ))
    (hn_ge : 1000 ≤ n)
    (hL_ge : 1000 ≤ Real.log ((n : ℝ) + 3))
    (hℓ_ge : 1000 ≤ Real.log (Real.log ((n : ℝ) + 3)))
    (hL_div : 20 * Real.log (Real.log ((n : ℝ) + 3)) ≤ Real.log ((n : ℝ) + 3))
    (hL_rpow : Real.log ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ (1 / 12 : ℝ))
    (hb₀_def : b₀ = Nat.floor (Real.log ((n : ℝ) + 3) /
      (10 * Real.log (Real.log ((n : ℝ) + 3)))))
    (hS_def : S = n / b₀ + Nat.floor ((n : ℝ) * Real.log ((Real.log ((n : ℝ) + 3)) ^ 2) /
      (Real.log ((n : ℝ) + 3) / 10))) :
    let L := Real.log ((n : ℝ) + 3)
    let ℓ := Real.log L
    let R := L ^ 2
    let w := L / 10
    (S + 1 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n) ^ S *
      anchorProjectionFactor n b₀ R w rowScale ≤
      (2 : ℝ) ^ (1000 * (n : ℝ) ^ 2 * ℓ / L) := by
  let L := Real.log ((n : ℝ) + 3)
  let ℓ := Real.log L
  let σ := 10 * (Real.log (n : ℝ) + 2)
  let B := (2 * Real.sqrt (b₀ : ℝ)) ^ b₀ * Real.exp (L / 10)
  let C_ball := (3 / 2 : ℝ) * Real.exp (Real.pi * σ ^ 2 * B ^ 2)
  have hn_real : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  obtain ⟨hb₀_ge, -, hb₀_real_le⟩ := rankThreshold_bounds hℓ_ge hL_div hb₀_def
  have hS_le : (S : ℝ) ≤ 40 * (n : ℝ) * ℓ / L :=
    anchor_bound hL_ge hℓ_ge hL_div hb₀_def hS_def
  have hσ_nonneg : 0 ≤ σ := by
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    dsimp [σ]
    linarith
  have hσ_le : σ ≤ 11 * L := by
    have hlogn : Real.log (n : ℝ) ≤ L := Real.log_le_log (by linarith) (by linarith)
    dsimp [σ]
    linarith
  exact large_n_arith_core hrow_nonneg hrow_le hn_ge hL_ge hℓ_ge hL_rpow rfl rfl
    hσ_nonneg hσ_le hb₀_ge hb₀_real_le hS_le rfl rfl

end HadamardCount.CodeCountArithmetic
